@[expose] public section

open Filter Set MeasureTheory

open scoped Topology NNReal Pointwise InnerProductSpace Matrix

namespace Optimization

section AvoidAndStabilize

lemma clarkeGrad_subset_convexHull_avoid {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {W : Set (Fin n → ℝ)} (hW_null : volume (Set.univ \ W) = 0)
    (hf : LocallyLipschitz f) (x : Fin n → ℝ) :
    clarkeGrad f x ⊆ convexHull ℝ (bouligandGradAvoid f W x) := by
  obtain ⟨K, U, hU, hlip⟩ := hf x
  let B : Set ((Fin n → ℝ) →L[ℝ] ℝ) := {L | clmToPi L ∈ bouligandGradAvoid f W x}
  have hB_sub : B ⊆ Metric.closedBall 0 (K : ℝ) := by
    rintro L ⟨u, hux, hud, huf⟩
    have hLlim : Tendsto (fun k ↦ fderiv ℝ f (u k)) atTop (𝓝 L) := by
      simpa [Function.comp_def, piToCLM_clmToPi] using
        ((clmToPiCLE n).symm.continuous.tendsto (clmToPi L)).comp huf
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_tendsto hLlim.norm ((hux.eventually (interior_mem_nhds.2 hU)).mono fun k hk ↦
      norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.1 hk) hlip)
  have hB_closed : IsClosed B := by
    refine isSeqClosed_iff_isClosed.1 fun Ls L hLs hL ↦ ?_
    choose y hy using fun k : ℕ ↦
      show ∃ y : Fin n → ℝ, (y ∈ W ∧ DifferentiableAt ℝ f y) ∧
        dist y x < ((k : ℝ) + 1)⁻¹ ∧ dist (clmToPi (fderiv ℝ f y)) (clmToPi (Ls k)) <
          ((k : ℝ) + 1)⁻¹ by
        obtain ⟨u, hux, hud, huf⟩ := hLs k
        have h1 := hux.eventually
          (Metric.ball_mem_nhds x (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹))
        have h2 : ∀ᶠ m in atTop, clmToPi (fderiv ℝ f (u m)) ∈
            Metric.ball (clmToPi (Ls k)) ((k : ℝ) + 1)⁻¹ :=
          huf.eventually (Metric.ball_mem_nhds (clmToPi (Ls k))
            (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹))
        obtain ⟨m, hm1, hm2⟩ := (h1.and h2).exists
        exact ⟨u m, hud m, Metric.mem_ball.1 hm1, Metric.mem_ball.1 hm2⟩
    refine ⟨y, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ (hy k).2.1.le)
        (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))),
      fun k ↦ (hy k).1, ?_⟩
    have hLs_lim : Tendsto (fun k ↦ clmToPi (Ls k)) atTop (𝓝 (clmToPi L)) :=
      ((clmToPiCLE n).continuous.tendsto L).comp hL
    refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (dist_triangle (clmToPi (fderiv ℝ f (y k))) (clmToPi (Ls k)) (clmToPi L)).trans
        (add_le_add (hy k).2.2.le le_rfl)) ?_
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add
      (tendsto_iff_dist_tendsto_zero.1 hLs_lim)
  have hB_cpt : IsCompact B := (isCompact_closedBall 0 (K : ℝ)).of_isClosed_subset hB_closed hB_sub
  intro g₀ hg₀
  have hL₀ : piToCLM g₀ ∈ VariationalAnalysis.clarkeSubdiff f x :=
    VariationalAnalysis.clarkeJacobian_subset_clarkeSubdiff f x hg₀
  have hpi_sub : piToCLM g₀ ∈ convexHull ℝ B := by
    by_contra hnot
    obtain ⟨Λ, α, hlt, hgt⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ B) hB_cpt.convexHull.isClosed hnot
    let evalDual := Λ.toLinearMap.comp
      (LinearMap.toContinuousLinearMap : Module.Dual ℝ (Fin n → ℝ) ≃ₗ[ℝ] _).toLinearMap
    let v : Fin n → ℝ := (Module.evalEquiv ℝ (Fin n → ℝ)).symm evalDual
    have hv : ∀ L : (Fin n → ℝ) →L[ℝ] ℝ, Λ L = L v := fun L ↦
      (Module.apply_evalEquiv_symm_apply ℝ (Fin n → ℝ) L evalDual).symm
    have hr_exists : ∃ r > 0, Metric.ball x (2 * r) ⊆ interior U ∧
        ∀ z ∈ Metric.ball x (2 * r), z ∈ W → DifferentiableAt ℝ f z → fderiv ℝ f z v ≤ α := by
      by_contra hno; push Not at hno
      obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.1 (interior_mem_nhds.2 hU)
      let rn (k : ℕ) : ℝ := min (r₀ / 2) (((k : ℝ) + 1)⁻¹ / 2)
      choose zs hzs_b hzsW hzsd hzs_gt using fun k ↦
        hno (rn k) (lt_min (half_pos hr₀) (by positivity))
          ((Metric.ball_subset_ball
            (by linarith [min_le_left (r₀ / 2) (((k : ℝ) + 1)⁻¹ / 2)])).trans hball₀)
      obtain ⟨M, _, φ, hφ, hlim⟩ :=
        (isCompact_closedBall (0 : (Fin n → ℝ) →L[ℝ] ℝ) (K : ℝ)).tendsto_subseq fun k ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hball_k : zs k ∈ Metric.ball x (2 * rn k) := hzs_b k
          have hle_k : dist (zs k) x < r₀ := (Metric.mem_ball.1 hball_k).trans_le
            (by linarith [min_le_left (r₀ / 2) (((k : ℝ) + 1)⁻¹ / 2)])
          exact norm_fderiv_le_of_lipschitzOn ℝ (Filter.mem_of_superset
            (isOpen_interior.mem_nhds (hball₀ hle_k)) interior_subset) hlip
      have hzs_t : Tendsto zs atTop (𝓝 x) :=
        tendsto_iff_dist_tendsto_zero.2 <|
          squeeze_zero (g := fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) (fun _ ↦ dist_nonneg)
            (fun k ↦ by
              have hball_k : dist (zs k) x < 2 * rn k := Metric.mem_ball.1 (hzs_b k)
              dsimp only [rn] at hball_k
              linarith [hball_k, min_le_right (r₀ / 2) (((k : ℝ) + 1)⁻¹ / 2)])
            (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hM_in : M ∈ B := ⟨zs ∘ φ, hzs_t.comp hφ.tendsto_atTop,
        fun k ↦ ⟨hzsW (φ k), hzsd (φ k)⟩, ((clmToPiCLE n).continuous.tendsto M).comp hlim⟩
      exact (hv M ▸ hlt M (subset_convexHull ℝ B hM_in)).not_ge
        (ge_of_tendsto (((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto M).comp hlim)
          (.of_forall fun k ↦ (hzs_gt (φ k)).le))
    obtain ⟨r, hr, hball_sub, hderiv_le⟩ := hr_exists
    have hlimsup : VariationalAnalysis.clarkeDirDeriv f x v ≤ (α : EReal) := by
      rw [VariationalAnalysis.clarkeDirDeriv_def]
      refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      refine Filter.mem_of_superset (Filter.prod_mem_prod (Metric.ball_mem_nhds x hr)
        (Ioo_mem_nhdsGT (div_pos hr (by positivity : (0 : ℝ) < ‖v‖ + 1)))) ?_
      rintro ⟨y, t⟩ ⟨hy, ht0, htlt⟩
      exact EReal.coe_le_coe_iff.2 (diff_div_le_of_ae_fderiv_le_open hW_null hr
        (hlip.mono (hball_sub.trans interior_subset)) hderiv_le hy ht0 (by
          have h1 := (by nlinarith [norm_nonneg v] : t * ‖v‖ ≤ t * (‖v‖ + 1)).trans_lt
            (mul_lt_mul_of_pos_right htlt (by positivity))
          rwa [div_mul_cancel₀ _ (by positivity)] at h1))
    exact (hv (piToCLM g₀) ▸ hgt).not_ge (EReal.coe_le_coe_iff.1 ((hL₀ v).trans hlimsup))
  let e := (clmToPiCLE n).toLinearMap
  have himg : e '' B = bouligandGradAvoid f W x := by
    ext g; simp only [mem_image, B, mem_ofPred_eq]
    exact ⟨fun ⟨L, hL, hLg⟩ ↦ hLg ▸ hL, fun hg ↦ ⟨piToCLM g, by simpa [clmToPi_piToCLM] using hg,
      clmToPi_piToCLM g⟩⟩
  rw [← himg, ← e.image_convexHull]
  refine ⟨piToCLM g₀, hpi_sub, clmToPi_piToCLM g₀⟩

end AvoidAndStabilize
end Optimization
end
