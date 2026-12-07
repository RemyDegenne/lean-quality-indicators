public section

namespace Papers.arxiv_2412_18950

open scoped Matrix BigOperators

section BasisAndSystemMatrices

variable {m κ : Type*} {ρ : κ → Type*}

theorem spodAmpBlockDiagLM_apply [DecidableEq κ] (a_s : Sigma ρ → ℝ) :
    spodAmpBlockDiagLM a_s = spodAmpBlockDiag a_s := by rfl

end BasisAndSystemMatrices
end Papers.arxiv_2412_18950
end
