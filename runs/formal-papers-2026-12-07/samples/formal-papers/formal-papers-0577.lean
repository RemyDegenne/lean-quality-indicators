public section

open MeasureTheory ProbabilityTheory Filter Set

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_08732

section RealGrid

theorem isLocallyFinite_realGridDiscretization (πΨ : ℝ → ℝ) (hcont : Continuous πΨ)
    (hpos : ∀ ψ : ℝ, 0 < πΨ ψ) :
    IsLocallyFiniteDiscretization (realGridDiscretization πΨ hcont hpos) := by
  intro lam hlam ψ₀ R
  let D := realGridDiscretization πΨ hcont hpos
  let a : ℤ := ⌈(ψ₀ - (lam + max 0 R)) / lam⌉
  let b : ℤ := ⌊(ψ₀ + (lam + max 0 R)) / lam⌋
  have hfin : (D.toDiscretized lam '' ((fun z : ℤ ↦ (z : ℝ) * lam) '' Set.Icc a b)).Finite :=
    ((Set.finite_Icc a b).image _).image _
  refine hfin.subset fun u hu ↦ ?_
  obtain ⟨ζ, hζ_cell, hζ_ball⟩ := hu
  obtain ⟨ψ, rfl⟩ := D.toDiscretized_surjective lam u
  rw [D.cellOf_toDiscretized hlam] at hζ_cell
  let z : ℤ := ⌊ψ / lam⌋
  have hζ_mem : ζ ∈ Set.Ico ((z : ℝ) * lam) (((z : ℝ) + 1) * lam) := hζ_cell
  rw [Set.mem_Ico, add_mul, one_mul] at hζ_mem
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hζ_ball
  have hmax : R ≤ max 0 R := le_max_right 0 R
  have hz_mem : z ∈ Set.Icc a b :=
    ⟨Int.ceil_le.mpr ((div_le_iff₀ hlam).mpr (by linarith [hζ_mem.1, hζ_mem.2, hζ_ball.1])),
      Int.le_floor.mpr ((le_div_iff₀ hlam).mpr (by linarith [hζ_mem.1, hζ_mem.2, hζ_ball.2]))⟩
  refine ⟨(z : ℝ) * lam, ⟨z, hz_mem, rfl⟩, D.discretizedSpace_ext ?_⟩
  change realGridRep lam ((z : ℝ) * lam) = realGridRep lam ψ
  simp [realGridRep_apply, z, mul_div_cancel_right₀ _ hlam.ne', Int.floor_intCast]

end RealGrid
end Papers.arxiv_2406_08732
end
