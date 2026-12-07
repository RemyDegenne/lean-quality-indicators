@[expose] public section

open Real

open scoped ENNReal

namespace Papers.arxiv_2104_13006

theorem dimH_engelPhiLevelSet {ϕ : ℕ → ℝ}
    (hϕ_pos : ∀ n ≥ 1, 0 < ϕ n)
    (hϕ_mono : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → ϕ m ≤ ϕ n)
    (hϕ_super : Filter.Tendsto (fun n : ℕ ↦ ϕ n / Real.log (n : ℝ))
      Filter.atTop Filter.atTop) :
    dimH (engelPhiLevelSet ϕ) = (engelPhiExpBase ϕ)⁻¹ :=
  le_antisymm (dimH_engelPhiLevelSet_le_inv_engelPhiExpBase hϕ_pos hϕ_super)
    (inv_engelPhiExpBase_le_dimH_engelPhiLevelSet hϕ_pos hϕ_mono hϕ_super)

end Papers.arxiv_2104_13006
end
