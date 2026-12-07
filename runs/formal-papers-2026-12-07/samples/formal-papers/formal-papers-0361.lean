@[expose] public section

open scoped Topology

namespace Papers.arxiv_2504_00166

namespace MirrorOrbit

section MultiplierPeriod

variable (M : MirrorOrbit) (hΔ : M.discriminant < 0) {a b : ℕ} (hb : 0 < b)
  (hmult : mirrorComplexMultiplier M.μ M.ℰ =
    Complex.exp (↑((a : ℝ) / (b : ℝ) * (2 * Real.pi)) * Complex.I))

include hΔ hb hmult

theorem sigma₁_periodic (n : ℤ) : M.sigma₁ (n + (b : ℤ)) = M.sigma₁ n := by
  apply Complex.ofReal_injective
  rw [M.ofReal_sigma₁_eq_mirrorMobiusInv hΔ (n + (b : ℤ)), M.ofReal_sigma₁_eq_mirrorMobiusInv hΔ n,
    M.unitCircleCoord_periodic hΔ hb hmult n]

end MultiplierPeriod
end MirrorOrbit
end Papers.arxiv_2504_00166
end
