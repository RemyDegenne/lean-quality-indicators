@[expose] public section

namespace Papers.arxiv_2301_08538

open CategoryTheory CategoryTheory.Limits

universe u v

section SDetermined

variable {C : Type v} [PartialOrder C]

theorem upset_def (T : Set C) : upset T = {c : C | ∃ t ∈ T, t ≤ c} := rfl

end SDetermined
end Papers.arxiv_2301_08538
end
