@[expose] public section

namespace Dynamics

open Filter Function Metric Set

open scoped NNReal Topology

section PolarCurve

theorem isCompact_polarCurve {γ : ℝ → ℝ} (hcont : Continuous γ)
    (hper : Function.Periodic γ (2 * Real.pi)) : IsCompact (polarCurve γ) := by
  let f : ℝ → ℂ := fun θ ↦ (γ θ : ℂ) * Complex.exp (θ * Complex.I)
  have hf_cont : Continuous f := by fun_prop
  have hf_per : Function.Periodic f (2 * Real.pi) := by
    intro θ
    simp only [f, hper θ]
    have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add,
        show (2 * (Real.pi : ℂ)) * Complex.I = 2 * Real.pi * Complex.I by ring,
        Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
  rw [polarCurve_def]
  change IsCompact (Set.range f)
  rw [← hf_per.image_Icc Real.two_pi_pos 0]
  exact isCompact_Icc.image hf_cont

end PolarCurve
end Dynamics
end
