@[expose] public section

noncomputable section

open Real Set

open scoped Topology ContDiff

namespace Papers.arxiv_2605_26939

@[simp, grind =]
theorem mem_similarityDomain_iff (a n : ℝ) (U : Set ℝ) (p : ℝ × ℝ) :
    p ∈ similarityDomain a n U ↔ 0 < p.1 + a ∧ similarityVar a n p.1 p.2 ∈ U :=
  Iff.rfl

end Papers.arxiv_2605_26939
end
end
