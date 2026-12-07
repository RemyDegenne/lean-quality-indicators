@[expose] public section

noncomputable section

open Complex Filter Finset MeasureTheory Polynomial Set

open scoped ContDiff Nat Real SchwartzMap Topology

namespace Papers.arxiv_1703_04942

section PochhammerAndLaguerre

lemma hnab_def (a b : ℝ) (n : ℕ) :
    hnab a b n = Real.Gamma ((n : ℝ) + 1 + a) / Real.Gamma ((n : ℝ) + 1 + a - b) := rfl

end PochhammerAndLaguerre
end Papers.arxiv_1703_04942
end
end
