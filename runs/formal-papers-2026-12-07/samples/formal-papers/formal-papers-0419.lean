public section

open Filter Set Topology ContinuousLinearMap

open scoped InnerProductSpace ENNReal NNReal lp

namespace Papers.arxiv_2107_09606

section OrthonormalBasisChar

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem SubspacesDoPhaseRetrieval.doesPhaseRetrieval_orthonormalBasis
    {W : ι → Submodule ℝ H} [∀ i, (W i).HasOrthogonalProjection]
    (hW : SubspacesDoPhaseRetrieval W) {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (b : ∀ i, OrthonormalBasis (κ i) ℝ (W i)) :
    DoesPhaseRetrieval (fun p : Σ i, κ i ↦ (b p.1 p.2 : H)) := by
  refine doesPhaseRetrieval_iff.mpr fun x y hxy ↦ (subspacesDoPhaseRetrieval_iff.mp hW) x y
    fun i ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_starProjection_eq_sum_orthonormalBasis (W i) (b i) x,
    norm_sq_starProjection_eq_sum_orthonormalBasis (W i) (b i) y]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hxy ⟨i, j⟩]

end OrthonormalBasisChar
end Papers.arxiv_2107_09606
end
