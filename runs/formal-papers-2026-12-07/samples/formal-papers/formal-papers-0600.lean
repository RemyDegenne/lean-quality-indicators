@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2605_19621

section ExplicitRegularizers

@[simp, grind =]
lemma graphTVReg_apply {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (x : V → ℝ) :
    graphTVReg G x = ∑ i : V, ∑ j ∈ G.neighborFinset i, |x j - x i| := rfl

end ExplicitRegularizers
end Papers.arxiv_2605_19621
end
