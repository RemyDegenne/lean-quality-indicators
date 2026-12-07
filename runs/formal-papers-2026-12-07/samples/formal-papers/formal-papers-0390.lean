namespace Papers.arxiv_2502_17359

noncomputable section

public section

open MeasureTheory Filter Set Topology

theorem lemma_2_1_concave_derivs_of_differentiable (D : FundamentalDiagramData)
    {N0 kInv : ℝ → ℝ} {x t s₀ : ℝ} (hs₀ : s₀ < t)
    (hkCont : ContinuousAt kInv (x / (t - s₀)))
    (hkProp : ∀ᶠ w in 𝓝 (x / (t - s₀)),
      kInv w ∈ Set.Ioo (0 : ℝ) D.kj ∧ HasDerivAt D.q w (kInv w))
    (hatt : concaveNewellVariationalCount D.q D.kj N0 x t =
      concaveNewellCharCount D.q D.kj N0 x t s₀)
    (hbdd : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      BddBelow { y : ℝ | ∃ s < p.2, y = concaveNewellCharCount D.q D.kj N0 p.1 p.2 s })
    (hdx : DifferentiableAt ℝ (fun x' ↦ concaveNewellVariationalCount D.q D.kj N0 x' t) x)
    (hdt : DifferentiableAt ℝ (fun t' ↦ concaveNewellVariationalCount D.q D.kj N0 x t') t) :
    HasDerivAt (fun x' ↦ concaveNewellVariationalCount D.q D.kj N0 x' t)
        (-kInv (x / (t - s₀))) x ∧
      HasDerivAt (fun t' ↦ concaveNewellVariationalCount D.q D.kj N0 x t')
        (D.q (kInv (x / (t - s₀)))) t := by
  have hbdd_x := ((continuous_id.prodMk continuous_const).tendsto x).eventually hbdd
  have hbdd_t := ((continuous_const.prodMk continuous_id).tendsto t).eventually hbdd
  have hmin_x : IsLocalMin (fun x' ↦ concaveNewellCharCount D.q D.kj N0 x' t s₀ -
      concaveNewellVariationalCount D.q D.kj N0 x' t) x := by
    refine Filter.Eventually.mono hbdd_x fun x' hx' ↦ ?_
    change concaveNewellCharCount D.q D.kj N0 x t s₀ -
        concaveNewellVariationalCount D.q D.kj N0 x t ≤
      concaveNewellCharCount D.q D.kj N0 x' t s₀ -
        concaveNewellVariationalCount D.q D.kj N0 x' t
    rw [hatt, sub_self]
    exact sub_nonneg.mpr (lemma_2_1_concave_variational_le hx' hs₀)
  have hmin_t : IsLocalMin (fun t' ↦ concaveNewellCharCount D.q D.kj N0 x t' s₀ -
      concaveNewellVariationalCount D.q D.kj N0 x t') t := by
    refine Filter.Eventually.mono (hbdd_t.and (isOpen_Ioi.mem_nhds hs₀)) fun t' ht' ↦ ?_
    change concaveNewellCharCount D.q D.kj N0 x t s₀ -
        concaveNewellVariationalCount D.q D.kj N0 x t ≤
      concaveNewellCharCount D.q D.kj N0 x t' s₀ -
        concaveNewellVariationalCount D.q D.kj N0 x t'
    rw [hatt, sub_self]
    exact sub_nonneg.mpr (lemma_2_1_concave_variational_le ht'.1 ht'.2)
  have hx0 := hmin_x.hasDerivAt_eq_zero
    ((concaveNewellCharCount_hasDerivAt_x (N0 := N0) D.hk hs₀ hkCont hkProp).sub hdx.hasDerivAt)
  have ht0 := hmin_t.hasDerivAt_eq_zero
    ((concaveNewellCharCount_hasDerivAt_t (N0 := N0) D.hk hs₀ hkCont hkProp).sub hdt.hasDerivAt)
  exact ⟨(show deriv (fun x' ↦ concaveNewellVariationalCount D.q D.kj N0 x' t) x =
      -kInv (x / (t - s₀)) by linarith) ▸ hdx.hasDerivAt,
    (show deriv (fun t' ↦ concaveNewellVariationalCount D.q D.kj N0 x t') t =
      D.q (kInv (x / (t - s₀))) by linarith) ▸ hdt.hasDerivAt⟩

end
end
end Papers.arxiv_2502_17359
