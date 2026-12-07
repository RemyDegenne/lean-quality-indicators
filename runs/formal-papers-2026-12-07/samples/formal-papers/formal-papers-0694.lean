public section

noncomputable section

open scoped Topology ENNReal

namespace Papers.arxiv_2411_11184

attribute [local instance] decidableEqWordBA

@[simp] theorem val_monomialInfty {n : ℕ} (α : Word n) (c : ℝ) :
    (monomialInfty n α c).val = monomial α c := by rfl

end Papers.arxiv_2411_11184
end
end
