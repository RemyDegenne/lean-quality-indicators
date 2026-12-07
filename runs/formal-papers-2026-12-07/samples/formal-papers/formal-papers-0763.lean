@[expose] public section

namespace Papers.arxiv_2508_15695

open Filter Topology

open scoped Real

section InverseHeatISPF

theorem erratum_ispf_source_counterexample :
    (deriv (fun τ ↦ ispfExactTemp (1 / 2) τ) (1 / 2) -
        deriv (fun ξ ↦ ispfConductivity ξ * deriv (fun ζ ↦ ispfExactTemp ζ (1 / 2)) ξ) (1 / 2) -
        ispfPrintedSource (1 / 2) * ispfTemporalSource (1 / 2) =
      5 * Real.exp (-3 / 2) * π) ∧
    (deriv (fun τ ↦ ispfExactTemp 1 τ) 0 -
        deriv (fun ξ ↦ ispfConductivity ξ * deriv (fun ζ ↦ ispfExactTemp ζ 0) ξ) 1 -
        ispfPrintedSource 1 * ispfTemporalSource 0 = 20 * π) ∧
    (ispfPrintedSource 1 = -(2 * π) ∧ ispfExactSource 1 = 2 * π) := by
  have hpde1 := ispfExact_pde (1 / 2) (1 / 2)
  have hpde2 := ispfExact_pde 1 0
  have hsin_half : Real.sin (π * (1 / 2 : ℝ)) = 1 := by
    rw [show π * (1 / 2 : ℝ) = π / 2 by ring, Real.sin_pi_div_two]
  have hcos_half : Real.cos (π * (1 / 2 : ℝ)) = 0 := by
    rw [show π * (1 / 2 : ℝ) = π / 2 by ring, Real.cos_pi_div_two]
  have hsrc1 : ispfExactSource (1 / 2) - ispfPrintedSource (1 / 2) = π := by
    simp only [ispfExactSource, ispfPrintedSource, hsin_half, hcos_half]
    ring
  have hsrc2 : ispfExactSource 1 - ispfPrintedSource 1 = 4 * π := by
    simp only [ispfExactSource, ispfPrintedSource, mul_one, Real.sin_pi, Real.cos_pi]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      deriv (fun τ ↦ ispfExactTemp (1 / 2) τ) (1 / 2) -
          deriv (fun ξ ↦ ispfConductivity ξ * deriv (fun ζ ↦ ispfExactTemp ζ (1 / 2)) ξ) (1 / 2) -
          ispfPrintedSource (1 / 2) * ispfTemporalSource (1 / 2)
        = (ispfExactSource (1 / 2) - ispfPrintedSource (1 / 2)) * ispfTemporalSource (1 / 2) := by
            linarith
      _ = π * (5 * Real.exp (-3 * (1 / 2))) := by rw [hsrc1, ispfTemporalSource]
      _ = 5 * Real.exp (-3 / 2) * π := by
          rw [show (-3 : ℝ) * (1 / 2) = -3 / 2 by norm_num]
          ring
  · calc
      deriv (fun τ ↦ ispfExactTemp 1 τ) 0 -
          deriv (fun ξ ↦ ispfConductivity ξ * deriv (fun ζ ↦ ispfExactTemp ζ 0) ξ) 1 -
          ispfPrintedSource 1 * ispfTemporalSource 0
        = (ispfExactSource 1 - ispfPrintedSource 1) * ispfTemporalSource 0 := by linarith
      _ = 4 * π * (5 * Real.exp (-3 * 0)) := by rw [hsrc2, ispfTemporalSource]
      _ = 20 * π := by
          simp only [mul_zero, Real.exp_zero, mul_one]
          ring
  · simp only [ispfPrintedSource, mul_one, Real.sin_pi]
    ring
  · simp only [ispfExactSource, mul_one, Real.sin_pi, Real.cos_pi]
    ring

end InverseHeatISPF
end Papers.arxiv_2508_15695
end
