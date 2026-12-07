public section

open Filter Set BigOperators Optimization

open scoped InnerProductSpace NNReal ENNReal Topology

namespace PaperLib.Optimization

section WindowConvergence

variable {E : Type*}

section NormedLiminf

variable [NormedAddCommGroup E]

section InnerWindow

variable [InnerProductSpace ℝ E]

theorem liminf_norm_subgrad_eq_zero_of_nonmonotoneBacktrackStep
    {f : E → ℝ} {x g d : ℕ → E} {η : ℕ → ℝ} {M : ℕ} {L C σ γ μ ν ε : ℝ}
    (hsub : IsSubdifferentiableOn Set.univ f) (hL : HasLipschitzSubdiff L f) (hL_pos : 0 < L)
    (hC : ∀ z, f z ≤ f (x 0) → C ≤ f z) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hη_pos : ∀ k, 0 < η k) (hη_sum : Summable η)
    (hg : ∀ k, g k ∈ hilbertSubdiff f (x k))
    (hμ : 0 < μ) (hν : 0 < ν) (hε : 0 < ε) (hd_norm : ∀ k, μ * ‖g k‖ ≤ ‖d k‖ ∧ ‖d k‖ ≤ ν)
    (hd_angle : ∀ k, ⟪d k, g k⟫_ℝ ≤ -ε * (‖d k‖ * ‖g k‖))
    (hx_step : ∀ k, x (k + 1) = x k +
      nonmonotoneBacktrackStep f (windowMax f x M k) σ γ (η k) (x k) (g k) (d k) • d k) :
    (IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖g k‖) ∧
        IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖g k‖)) ∧
      liminf (fun k ↦ ‖g k‖) atTop = 0 ∧ liminf (fun k ↦ (‖g k‖₊ : ℝ≥0∞)) atTop = 0 ∧
      ∀ δ > 0, ∀ N : ℕ, ∃ k ≥ N, ‖g k‖ < δ := by
  have hsmooth : TauCeti.HasLipschitzGrad L f (fun z ↦ (hsub z (mem_univ z)).choose) :=
    hasLipschitzGrad_of_isSubdifferentiable_of_hasLipschitzSubdiff hsub hL
      fun z ↦ (hsub z (mem_univ z)).choose_spec
  refine liminf_norm_subgrad_eq_zero_of_nonmonotone_backtrack
    (h := fun k ↦ nonmonotoneBacktrackExp f (windowMax f x M k) σ γ (η k) (x k) (g k) (d k))
    hsub hL hL_pos hC hσ0 hγ0 hγ1 (fun k ↦ (hη_pos k).le) hη_sum hg hμ hν hε hd_norm hd_angle
    hx_step fun k ↦ nonmonotoneBacktrackExp_spec ?_
  obtain ⟨m, hm⟩ := exists_pow_satisfiesNonmonotoneStep_of_continuousAt
    (W := windowMax f x M k) (γ := γ) (g := g k) (d := d k) hσ0 hσ1
    (le_windowMax_self f x M k) hsmooth.continuous.continuousAt (hη_pos k)
  exact ⟨m, hm.2⟩

end InnerWindow
end NormedLiminf
end WindowConvergence
end PaperLib.Optimization
end
