public section

open Filter Topology

open scoped Pointwise

namespace Papers.arxiv_2107_00117

section AffineMajorants

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

lemma hasAffineMajorantOn_def (S : Set E) (f : E → EReal) :
    HasAffineMajorantOn S f = ∃ φ : E →ᵃ[ℝ] ℝ, IsAffineMajorantOn S f φ := by rfl

end AffineMajorants
end Papers.arxiv_2107_00117
end
