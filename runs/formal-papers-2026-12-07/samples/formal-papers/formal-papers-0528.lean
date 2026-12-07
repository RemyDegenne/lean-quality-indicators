public section

namespace Papers.arxiv_2112_02350

open ContinuousLinearMap Module Submodule TopologicalSpace

open scoped ENNReal InnerProductSpace

noncomputable section

universe u v u₁ u₂ u₃ u₄

section OrthogonalKerRangeDiag

variable {n : ℕ} {H : Fin n → Type u}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]

@[simp, grind =]
theorem piLpProdEquiv_symm_apply {ι : Type*} [Fintype ι] (A B : ι → Type u)
    [∀ i, SeminormedAddCommGroup (A i)] [∀ i, Module ℂ (A i)]
    [∀ i, SeminormedAddCommGroup (B i)] [∀ i, Module ℂ (B i)]
    (p : WithLp 2 (PiLp 2 A × PiLp 2 B)) (i : ι) :
    (piLpProdEquiv A B).symm p i = WithLp.toLp 2 (p.fst i, p.snd i) := by
  unfold piLpProdEquiv
  rfl

end OrthogonalKerRangeDiag
end
end Papers.arxiv_2112_02350
end
