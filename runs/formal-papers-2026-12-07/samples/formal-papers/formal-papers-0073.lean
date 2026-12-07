public section

open Bundle Function Manifold

open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Polynomial Topology

noncomputable section

namespace Papers.arxiv_2308_09203

@[simp, grind =]
theorem mem_multPolySupport_iff {ℵ : MultFunc} {p : ℂ[X]} :
    p ∈ multPolySupport ℵ ↔
      ∃ μ : ℂ, (∃ n : ℕ, ℵ (μ, n) ≠ 0) ∧ Polynomial.X - Polynomial.C μ = p := by
  simp [multPolySupport]

end Papers.arxiv_2308_09203
end
end
