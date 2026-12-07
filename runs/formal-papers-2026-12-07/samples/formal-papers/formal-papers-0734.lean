public section

namespace Papers.arxiv_2110_12366

open Filter Set Topology

open scoped Matrix

section Proposition24

variable {N d : ℕ}

theorem hasDerivAt_inner_mean_homogSphereSol {κ : ℝ}
    {y : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : IsContinuousLoheSphereSol (fun _ ↦ 0) κ y)
    (hy₀ : ∀ k, ‖y k 0‖ = 1) (i : Fin N) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ inner ℝ (y i s) (sphereMean (fun k ↦ y k s)))
      ((N : ℝ)⁻¹ * ∑ j : Fin N, κ * inner ℝ (y i t + y j t) (sphereMean (fun k ↦ y k t)) *
        (1 - inner ℝ (y i t) (y j t))) t := by
  have hfun : (fun s ↦ inner ℝ (y i s) (sphereMean (fun k ↦ y k s))) =
      fun s ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, inner ℝ (y i s) (y j s) :=
    funext fun s ↦ inner_mean_eq_avg' (fun k ↦ y k s) i
  rw [hfun]
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    hasDerivAt_inner_homogSphereSol hy hy₀ i j ht).const_mul ((N : ℝ)⁻¹)

end Proposition24
end Papers.arxiv_2110_12366
end
