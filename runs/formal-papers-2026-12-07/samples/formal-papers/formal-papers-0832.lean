public section

noncomputable section

namespace Papers.arxiv_2505_22589

open Filter Matrix Set

open scoped Topology

@[simp] theorem psiNat_apply (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) (m0 mChi : ℝ) (a : ℕ) :
    psiNat N κ θ m0 mChi a = kNat N m0 mChi a * ((κ * pExt N θ a)⁻¹ - κ * pExt N θ a) := by rfl

end Papers.arxiv_2505_22589
end
end
