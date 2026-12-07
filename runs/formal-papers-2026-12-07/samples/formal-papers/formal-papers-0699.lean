public section

open Filter Function Matrix MeasureTheory Set

open scoped ContDiff Interval Topology

namespace Papers.arxiv_1402_5827

variable {N M : ℕ}
  {A : ℝ → Matrix (Fin N) (Fin N) ℝ}
  {L L₀ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
  {Lfam : Fin N → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
  {lam : Fin M → ℝ → ℝ} {lam0 : Fin N → ℝ}
  {γ δx δv : ℝ → EuclideanSpace ℝ (Fin N)}
  {t t₀ t₁ : ℝ}

theorem remark_R1_auxiliary_counts (hMN : M < N)
    (hA0 : (A t)ᵀ *ᵥ velGrad L₀ t (γ t) (deriv γ t) = 0) :
    (Finset.univ.filter (fun j : Fin N ↦ M ≤ j.1)).card = N - M ∧
    (Finset.univ.filter (fun j : Fin N ↦ M ≤ j.1 ∧ j.1 + 1 < N)).card = N - M - 1 ∧
    (∀ dlam : Fin M → ℝ,
      (∀ ν : Fin N, modifiedEulerLagrange A L₀ γ t ν =
        ∑ α : Fin M, dlam α * velPartial (Lfam (Fin.castLE hMN.le α)) t (γ t) (deriv γ t) ν) ↔
      eulerLagrangeVec L₀ γ t =
        (velocityJacobian Lfam t (γ t) (deriv γ t))ᵀ *ᵥ padMultipliers hMN.le dlam) := by
  have hcard1 : (Finset.univ.filter (fun j : Fin N ↦ M ≤ j.1)).card = N - M := by
    rw [← Fintype.card_fin (N - M)]
    refine Finset.card_bij (fun j _ ↦ ⟨j.1 - M, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun k _ ↦ ?_)
    · have h1 : M ≤ j₁.1 := (Finset.mem_filter.mp hj₁).2
      have h2 : M ≤ j₂.1 := (Finset.mem_filter.mp hj₂).2
      have hval := congrArg Fin.val h; dsimp only at hval
      exact Fin.ext (by omega)
    · refine ⟨⟨M + k.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩
  have hcard2 : (Finset.univ.filter (fun j : Fin N ↦ M ≤ j.1 ∧ j.1 + 1 < N)).card =
      N - M - 1 := by
    rw [← Fintype.card_fin (N - M - 1)]
    refine Finset.card_bij (fun j hj ↦ ⟨j.1 - M, by
        have h := (Finset.mem_filter.mp hj).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun k _ ↦ ?_)
    · have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      have hval := congrArg Fin.val h; dsimp only at hval
      exact Fin.ext (by omega)
    · refine ⟨⟨M + k.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩
  refine ⟨hcard1, hcard2, fun dlam ↦ ?_⟩
  have hDL0 : modifiedEulerLagrangeVec A L₀ γ t = eulerLagrangeVec L₀ γ t := by
    rw [modifiedEulerLagrangeVec_eq_sub_transpose_mulVec, hA0, sub_zero]
  constructor
  · intro h; ext ν
    have hν := h ν
    rw [← modifiedEulerLagrangeVec_apply, hDL0, eulerLagrangeVec_apply] at hν
    simpa [eulerLagrangeVec_apply, transpose_mulVec_padMultipliers] using hν
  · intro h ν
    have hν := congrFun h ν
    rw [← modifiedEulerLagrangeVec_apply, hDL0, eulerLagrangeVec_apply]
    simpa [eulerLagrangeVec_apply, transpose_mulVec_padMultipliers] using hν

end Papers.arxiv_1402_5827
end
