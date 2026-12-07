public section

noncomputable section

namespace Papers.arxiv_2411_17553

open InnerProductSpace Laplacian Filter

open scoped RealInnerProductSpace Gradient Topology

theorem fredholmNontrivialSet_subset_auxKernelSet {n : ℕ} {D H : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop}
    (L : (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) → (D →L[ℝ] H))
    (emb : D → EuclideanSpace ℝ (Fin n) → ℝ)
    (hemb_ker : ∀ A v, L A v = 0 → MemEllipticKer Ω bc A (emb v))
    (hemb_nontriv : ∀ v : D, v ≠ 0 → ∃ x ∈ Ω, emb v x ≠ 0) :
    fredholmNontrivialSet L ⊆ auxKernelSet Ω bc := by
  rintro A ⟨hA_dom, _, v, hv_ne, hLv⟩
  exact ⟨hA_dom, emb v, hemb_ker A v hLv, hemb_nontriv v hv_ne⟩

end Papers.arxiv_2411_17553
end
end
