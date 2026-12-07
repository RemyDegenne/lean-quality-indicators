public section

namespace Papers.arxiv_1902_00946

open Filter Finset Metric Set

open scoped ENNReal NNReal Topology

section ZeroThroughput

variable {V : Type*}

theorem theorem_main_zero_lam {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (φ ωLink : Link Q → ℝ → ℝ)
    [∀ e, IsFlowDensity (φ e)] {o d : V} [IsTrafficNetwork Q o d]
    (x₀ : EuclideanSpace ℝ (Link Q)) (hx₀ : ∀ e, 0 ≤ x₀ e) :
    wardropEq Q φ ωLink o d 0 = 0 ∧ socialOptimum Q φ o d 0 = 0 ∧
      ∃ x : ℝ → EuclideanSpace ℝ (Link Q), IsZeroFlowTraj φ o d x₀ x ∧
        (∀ x', IsZeroFlowTraj φ o d x₀ x' → EqOn x' x (Set.Ici 0)) ∧
        ∃ α > 0, ∃ M ≥ 0, (∀ t ≥ 0, ‖flowVec φ (x t)‖ ≤ M * Real.exp (-α * t)) ∧
          Filter.Tendsto (fun t ↦ flowVec φ (x t)) Filter.atTop (𝓝 0) := by
  refine ⟨wardropEq_zero_lam φ ωLink o d, socialOptimum_zero_lam φ o d, ?_⟩
  obtain ⟨x, hx⟩ := exists_zeroFlowTraj (o := o) (d := d) φ hx₀
  refine ⟨x, hx, fun x' hx' ↦ zeroFlowTraj_eqOn_Ici hx' hx, ?_⟩
  let S₀ : ℝ := ∑ e : Link Q, x₀ e
  have hS₀_nn : 0 ≤ S₀ := Finset.sum_nonneg fun e _ ↦ hx₀ e
  have hx_sum_le : ∀ t ≥ 0, ∑ e : Link Q, x t e ≤ S₀ := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp [S₀, hx.x_zero]
    · let sumX : EuclideanSpace ℝ (Link Q) →L[ℝ] ℝ := ∑ e : Link Q, EuclideanSpace.proj e
      let q : ℝ → ℝ := fun s ↦ sumX (x s)
      have hq_cont : ContinuousOn q (Set.Icc 0 t) :=
        sumX.continuous.comp_continuousOn (hx.continuousOn.mono fun _ hs ↦ hs.1)
      have hq_deriv : ∀ s ∈ Set.Ioo 0 t, ∃ d_s : ℝ, d_s ≤ 0 ∧ HasDerivAt q d_s s := fun s hs ↦ by
        have hdq : HasDerivAt q (sumX (flowDrift Q o d 0 (flowVec φ (x s)) 0)) s :=
          ((sumX.hasFDerivAt.comp s (hx.hasDerivAt hs.1).hasFDerivAt).hasDerivAt).congr_deriv
            (by simp)
        have hle0 : sumX (flowDrift Q o d 0 (flowVec φ (x s)) 0) ≤ 0 := by
          have hval : sumX (flowDrift Q o d 0 (flowVec φ (x s)) 0) =
              ∑ j : Link Q, flowDrift Q o d 0 (flowVec φ (x s)) 0 j := by simp [sumX]
          rw [hval]; exact sum_flowDrift_le_lam 0
            (fun j ↦ by rw [flowVec_apply]; exact flowDensity_nonneg (hx.x_nonneg hs.1.le j)) 0
        exact ⟨sumX (flowDrift Q o d 0 (flowVec φ (x s)) 0), hle0, hdq⟩
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope q ht_pos hq_cont
        fun s hs ↦ let ⟨_, _, hd⟩ := hq_deriv s hs; hd.differentiableAt.differentiableWithinAt
      obtain ⟨_, hd_np, hdc⟩ := hq_deriv c hc
      rw [hdc.deriv, sub_zero, eq_div_iff ht_pos.ne'] at hslope
      have hq0 : q 0 = S₀ := by simp [q, sumX, S₀, hx.x_zero]
      have hqt : q t = ∑ e : Link Q, x t e := by simp [q, sumX]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hd_np ht_pos.le]
  have hx_le : ∀ t ≥ 0, ∀ e : Link Q, x t e ≤ S₀ := fun t ht e ↦
    (Finset.single_le_sum (fun j _ ↦ hx.x_nonneg ht j) (Finset.mem_univ e)).trans
      (hx_sum_le t ht)
  have hE_ne : (Finset.univ : Finset (Link Q)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (IsTrafficNetwork.nonempty_link (o := o) (d := d))
  let κ : ℝ := Finset.univ.inf' hE_ne fun e ↦ derivWithin (φ e) (Set.Ici 0) S₀
  have hκ_pos : 0 < κ := (Finset.lt_inf'_iff hE_ne).mpr fun e _ ↦
    derivWithin_pos_of_isFlowDensity hS₀_nn
  have hφ_low : ∀ (e : Link Q) {u : ℝ}, 0 ≤ u → u ≤ S₀ → κ * u ≤ φ e u := by
    intro e u hu0 huS
    rcases hu0.eq_or_lt with rfl | hu_pos
    · rw [mul_zero, IsFlowDensity.map_zero (φ := φ e)]
    · have hcont : ContinuousOn (φ e) (Set.Icc 0 u) :=
        (IsFlowDensity.contDiffOn (φ := φ e)).continuousOn.mono fun _ hs ↦ hs.1
      have hdiff : DifferentiableOn ℝ (φ e) (Set.Ioo 0 u) := fun c hc ↦
        ((hasDerivWithinAt_of_isFlowDensity hc.1.le).hasDerivAt
          (Ici_mem_nhds hc.1)).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (φ e) hu_pos hcont hdiff
      have hdc : deriv (φ e) c = derivWithin (φ e) (Set.Ici 0) c :=
        (derivWithin_of_mem_nhds (Ici_mem_nhds hc.1)).symm
      have hanti : derivWithin (φ e) (Set.Ici 0) S₀ ≤ derivWithin (φ e) (Set.Ici 0) c :=
        (strictAntiOn_derivWithin_of_isFlowDensity (φ := φ e)).antitoneOn hc.1.le hS₀_nn
          (hc.2.le.trans huS)
      have hle_slope : κ ≤ φ e u / u := by
        have hslope' : deriv (φ e) c = φ e u / u := by
          simpa [IsFlowDensity.map_zero (φ := φ e)] using hslope
        rw [← hslope', hdc]
        exact (Finset.inf'_le (fun j ↦ derivWithin (φ j) (Set.Ici 0) S₀)
          (Finset.mem_univ e)).trans hanti
      have hmul := (le_div_iff₀ hu_pos).mp hle_slope
      linarith
  have h0_sim : (0 : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) ∈ pathSimplex Q o d 0 :=
    (mem_pathSimplex_iff Q o d 0 0).mpr ⟨fun _ ↦ le_rfl, by simp⟩
  let w : Link Q → ℝ := cyclicLyapWeight Q o d 0
  obtain ⟨hw_bnd, hw_margin⟩ := cyclicLyapWeight_spec h0_sim
  obtain ⟨e₀⟩ := IsTrafficNetwork.nonempty_link (Q := Q) (o := o) (d := d)
  have hC_pos : 0 < cyclicLyapBound Q :=
    (zero_lt_one.trans_le (hw_bnd e₀).1).trans_le (hw_bnd e₀).2
  let α : ℝ := κ / cyclicLyapBound Q
  have hα_pos : 0 < α := div_pos hκ_pos hC_pos
  let wSum : EuclideanSpace ℝ (Link Q) →L[ℝ] ℝ := ∑ e : Link Q, w e • EuclideanSpace.proj e
  let L : ℝ → ℝ := fun s ↦ Real.exp (α * s) * wSum (x s)
  have hwSum_apply : ∀ z : EuclideanSpace ℝ (Link Q), wSum z = ∑ e : Link Q, w e * z e := fun z ↦ by
    simp [wSum]
  have hLyap_decay : ∀ t ≥ 0, L t ≤ L 0 := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | ht_pos
    · exact le_rfl
    · have hL_cont : ContinuousOn L (Set.Icc 0 t) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (wSum.continuous.comp_continuousOn (hx.continuousOn.mono fun _ hs ↦ hs.1))
      have hL_deriv : ∀ s ∈ Set.Ioo 0 t, ∃ d_s : ℝ, d_s ≤ 0 ∧ HasDerivAt L d_s s := fun s hs ↦ by
        have hs0 : 0 ≤ s := hs.1.le
        have hd_w : HasDerivAt (fun r ↦ wSum (x r))
            (∑ i : Link Q, w i * flowDrift Q o d 0 (flowVec φ (x s)) 0 i) s := by
          have hd : HasDerivAt (fun r ↦ wSum (x r))
              (wSum (flowDrift Q o d 0 (flowVec φ (x s)) 0)) s :=
            ((wSum.hasFDerivAt.comp s
              (hx.hasDerivAt hs.1).hasFDerivAt).hasDerivAt).congr_deriv (by simp)
          simpa [hwSum_apply] using hd
        have hd_exp : HasDerivAt (fun r : ℝ ↦ Real.exp (α * r)) (α * Real.exp (α * s)) s := by
          simpa only [mul_one, mul_comm (Real.exp _)] using ((hasDerivAt_id' s).const_mul α).exp
        have hdL : HasDerivAt L (Real.exp (α * s) *
            (α * wSum (x s) + ∑ i : Link Q, w i * flowDrift Q o d 0 (flowVec φ (x s)) 0 i)) s :=
          (hd_exp.mul hd_w).congr_deriv (by ring)
        have hswap : (∑ i : Link Q, w i * localChoice Q o d 0 i *
              ∑ j ∈ inLinks Q i.1, φ j (x s j)) =
            ∑ j : Link Q, φ j (x s j) *
              ∑ i ∈ outLinks Q j.2.1, localChoice Q o d 0 i * w i := by
          simp_rw [inLinks_def, outLinks_def, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs with h1 h2 h3
          · ring
          · exact (h2 h1.symm).elim
          · exact (h1 h3.symm).elim
          · rfl
        have hdrift_eq : (∑ i : Link Q, w i * flowDrift Q o d 0 (flowVec φ (x s)) 0 i) =
            - ∑ j : Link Q, φ j (x s j) *
              (w j - ∑ i ∈ outLinks Q j.2.1, localChoice Q o d 0 i * w i) := by
          have h1 : (∑ i : Link Q, w i * flowDrift Q o d 0 (flowVec φ (x s)) 0 i) =
              (∑ i : Link Q, w i * localChoice Q o d 0 i * ∑ j ∈ inLinks Q i.1, φ j (x s j)) -
                ∑ j : Link Q, φ j (x s j) * w j := by
            simp only [flowDrift_apply, flowVec_apply, ite_self, zero_add, mul_sub,
              Finset.sum_sub_distrib]
            congr 1
            · exact Finset.sum_congr rfl fun _ _ ↦ by ring
            · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          rw [h1, hswap, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hdrift_le : (∑ i : Link Q, w i * flowDrift Q o d 0 (flowVec φ (x s)) 0 i) ≤
            - (α * wSum (x s)) := by
          rw [hdrift_eq, hwSum_apply]
          have hstep1 : - ∑ j : Link Q, φ j (x s j) *
                (w j - ∑ i ∈ outLinks Q j.2.1, localChoice Q o d 0 i * w i) ≤
              - ∑ j : Link Q, φ j (x s j) := by
            rw [neg_le_neg_iff]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            simpa only [mul_one] using mul_le_mul_of_nonneg_left (hw_margin j)
              (flowDensity_nonneg (hx.x_nonneg hs0 j))
          have hstep2 : ∑ j : Link Q, α * (w j * x s j) ≤ ∑ j : Link Q, φ j (x s j) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            calc α * (w j * x s j)
                = (α * w j) * x s j := by ring
              _ ≤ (α * cyclicLyapBound Q) * x s j := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hw_bnd j).2 hα_pos.le) (hx.x_nonneg hs0 j)
              _ = κ * x s j := by dsimp [α]; rw [div_mul_cancel₀ _ hC_pos.ne']
              _ ≤ φ j (x s j) := hφ_low j (hx.x_nonneg hs0 j) (hx_le s hs0 j)
          rw [← Finset.mul_sum] at hstep2
          linarith
        exact ⟨_, mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith), hdL⟩
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope L ht_pos hL_cont
        fun s hs ↦ let ⟨_, _, hd⟩ := hL_deriv s hs; hd.differentiableAt.differentiableWithinAt
      obtain ⟨_, hd_np, hdc⟩ := hL_deriv c hc
      rw [hdc.deriv, sub_zero, eq_div_iff ht_pos.ne'] at hslope
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hd_np ht_pos.le]
  let M : ℝ := maxZeroSlope φ o d * ∑ e : Link Q, w e * x₀ e
  have hM_nn : 0 ≤ M := mul_nonneg (maxZeroSlope_pos φ o d).le
    (Finset.sum_nonneg fun e _ ↦ mul_nonneg (zero_le_one.trans (hw_bnd e).1) (hx₀ e))
  have hdecay : ∀ t ≥ 0, ‖flowVec φ (x t)‖ ≤ M * Real.exp (-α * t) := fun t ht ↦ by
    have hsum_x : ∑ e : Link Q, x t e ≤ Real.exp (-α * t) * ∑ e : Link Q, w e * x₀ e := by
      have h1 : ∑ e : Link Q, x t e ≤ wSum (x t) := by
        rw [hwSum_apply]
        exact Finset.sum_le_sum fun e _ ↦ by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw_bnd e).1 (hx.x_nonneg ht e)
      have hLt := hLyap_decay t ht
      dsimp only [L] at hLt
      rw [mul_zero, Real.exp_zero, one_mul, hx.x_zero] at hLt
      have hmul := mul_le_mul_of_nonneg_left hLt (Real.exp_pos (-α * t)).le
      have hexp_cancel : Real.exp (-α * t) * (Real.exp (α * t) * wSum (x t)) = wSum (x t) := by
        rw [← mul_assoc, ← Real.exp_add, show -α * t + α * t = 0 by ring, Real.exp_zero, one_mul]
      rw [hexp_cancel, hwSum_apply x₀] at hmul
      exact h1.trans hmul
    calc ‖flowVec φ (x t)‖
        ≤ ∑ e : Link Q, |flowVec φ (x t) e| := norm_le_sum_abs_eucl _
      _ = ∑ e : Link Q, φ e (x t e) := Finset.sum_congr rfl fun e _ ↦ by
          rw [flowVec_apply, abs_of_nonneg (flowDensity_nonneg (hx.x_nonneg ht e))]
      _ ≤ ∑ e : Link Q, maxZeroSlope φ o d * x t e := Finset.sum_le_sum fun e _ ↦ by
          have h := abs_flow_sub_le_maxZeroSlope (φ := φ) o d (hx.x_nonneg ht e) le_rfl e
          rwa [IsFlowDensity.map_zero (φ := φ e), sub_zero, sub_zero,
            abs_of_nonneg (flowDensity_nonneg (hx.x_nonneg ht e)),
            abs_of_nonneg (hx.x_nonneg ht e)] at h
      _ = maxZeroSlope φ o d * ∑ e : Link Q, x t e := (Finset.mul_sum _ _ _).symm
      _ ≤ M * Real.exp (-α * t) := by
          dsimp [M]; linarith [mul_le_mul_of_nonneg_left hsum_x (maxZeroSlope_pos φ o d).le]
  refine ⟨α, hα_pos, M, hM_nn, hdecay, ?_⟩
  have hexp_tend : Filter.Tendsto (fun t : ℝ ↦ M * Real.exp (-α * t)) Filter.atTop (𝓝 0) := by
    have hbot := (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα_pos)
      Filter.tendsto_id)
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hbot)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tend
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hdecay t ht)

end ZeroThroughput
end Papers.arxiv_1902_00946
end
