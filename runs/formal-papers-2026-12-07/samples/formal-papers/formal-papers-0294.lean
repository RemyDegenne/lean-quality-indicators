namespace Papers.arxiv_2408_16172

open MeasureTheory Filter

open scoped Topology

@[expose] public section

section LinearAndAdjointOperators

theorem adjointOpLA_def (a κ δ₁ δ₂ δ₃ ρ ε c_h : ℝ) (u_h v_h w_h u v w : ℝ → ℝ) :
    adjointOpLA a κ δ₁ δ₂ δ₃ ρ ε c_h u_h v_h w_h u v w = fun ξ ↦
      (c_h * deriv u ξ + reactionFu δ₁ (u_h ξ) (w_h ξ) * u ξ + deriv v_h ξ * deriv v ξ,
       (1 + κ - u_h ξ) * deriv (deriv v) ξ + c_h * deriv v ξ +
         reactionGv a δ₂ ρ (v_h ξ) (w_h ξ) * v ξ - deriv u_h ξ * deriv v ξ + δ₃ * w ξ,
       reactionFw δ₁ (u_h ξ) * u ξ + reactionGw δ₂ (v_h ξ) * v ξ +
         (1 / ε ^ 2) * deriv (deriv w) ξ + c_h * deriv w ξ - δ₃ * w ξ) := rfl

end LinearAndAdjointOperators
end
end Papers.arxiv_2408_16172
