@[expose] public section

namespace Papers.arxiv_2608_02103

open scoped unitInterval ENNReal NNReal

noncomputable section

section QuotientBijection

variable (p : ℕ) [Fact p.Prime]

theorem padicIntAddSubgroup_def :
    padicIntAddSubgroup p = (PadicInt.Coe.ringHom (p := p)).toAddMonoidHom.range := rfl

end QuotientBijection
end
end Papers.arxiv_2608_02103
end
