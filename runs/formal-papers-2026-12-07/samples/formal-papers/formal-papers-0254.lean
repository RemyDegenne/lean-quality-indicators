public section

open scoped BigOperators Matrix Topology

noncomputable section

namespace Papers.arxiv_2203_02628

open ProbabilityTheory

variable {S A : Type*}

section OptimalQBounds

variable [Fintype S] [Fintype A] [Nonempty A] {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ}

theorem optimalQ_nonneg (hP : IsMDPTransition P) (hR : IsBoundedReward R) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (sa : S × A) : 0 ≤ optimalQ P R γ hP hγ₀ hγ₁ sa := by
  have hit : ∀ n : ℕ, (0 : S × A → ℝ) ≤ (bellmanOp P R γ)^[n] 0 := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      intro sa'; rw [Function.iterate_succ_apply', bellmanOp_apply]
      exact add_nonneg (hR.nonneg sa') (mul_nonneg hγ₀ (Finset.sum_nonneg fun s' _ ↦
        mul_nonneg (hP.nonneg sa'.2 sa'.1 s')
          ((maxActionQ_zero s' : maxActionQ (0 : S × A → ℝ) s' = 0) ▸ maxActionQ_mono ih s')))
  exact ge_of_tendsto' (((continuous_apply sa).tendsto _).comp <|
    (contractingWith_bellmanOp hP hγ₀ hγ₁).tendsto_iterate_efixedPoint (edist_ne_top _ _))
    fun n ↦ hit n sa

end OptimalQBounds
end Papers.arxiv_2203_02628
end
end
