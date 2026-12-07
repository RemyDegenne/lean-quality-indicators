public section

noncomputable section

open Filter Finset MeasureTheory

open scoped ENNReal NNReal ProbabilityTheory Topology symmDiff

namespace ProbabilityTheory

section DownUpKernelDefs

variable {U : Type*} [Fintype U] [DecidableEq U]

theorem downUpKernel_apply {k : ℕ} (hk : 1 ≤ k) (π : Measure (SliceSubset U k))
    [IsFiniteMeasure π] (S : SliceSubset U k) :
    downUpKernel hk π S = ∑ S' : SliceSubset U k, downUpWeight k π S S' • Measure.dirac S' := by
  refine Measure.ext_iff_singleton.mpr fun S' ↦ ?_
  rw [downUpKernel_apply_singleton]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single S']
  · simp
  · intro T _ hT
    simp [hT.symm]
  · intro hnot
    exact absurd (Finset.mem_univ S') hnot

end DownUpKernelDefs
end ProbabilityTheory
end
end
