@[expose] public section

open Filter Topology

open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2512_09857

section OperatorCriteria

theorem orthonormal_compact_op_frechet_tfae {H F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℝ H)
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsFrechetSpace ℝ F]
    (T : H →ₗ[ℝ] F) :
    List.TFAE
      [ IsCompact (closure (T '' Metric.closedBall 0 1)),
        ∀ ℰ : Set H, IsOrthonormalBasisSet ℰ → IsCompact (closure (T '' ℰ)),
        ∀ x : ℕ → H, Orthonormal ℝ x → Tendsto (T ∘ x) atTop (𝓝 0),
        ∀ x : ℕ → H, IsBoundedOrthogonalSeq x → Tendsto (T ∘ x) atTop (𝓝 0),
        IsCompactOperator T ] := by
  have := ‹IsFrechetSpace ℝ F›.isUniformAddGroup
  have := ‹IsFrechetSpace ℝ F›.t2Space
  have := ‹IsFrechetSpace ℝ F›.completeSpace
  obtain ⟨q, -, hq⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := ℝ) (E := F)
  have htfae := orthonormal_compact_op_withSeminorms_tfae hH hq T
  have hlim_iff (x : ℕ → H) :
      Tendsto (fun n ↦ seminormDist q (T (x n)) 0) atTop (𝓝 0) ↔ Tendsto (T ∘ x) atTop (𝓝 0) :=
    tendsto_seminormDist_zero_iff hq
  simp only [hlim_iff] at htfae
  exact htfae

end OperatorCriteria
end Papers.arxiv_2512_09857
end
