@[expose] public section

namespace MovingBoundaryHeat

open scoped Topology

section Neumann

theorem ge_of_movingHeat_neumann_supersolution {s : ℝ → ℝ} {T m : ℝ} {u : ℝ → ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Icc 0 T))
    (hu_cont : ContinuousOn (Function.uncurry u) (movingHeatSlab s T))
    (hu_diff : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → DifferentiableAt ℝ (fun τ ↦ u x τ) t)
    (hu_cd : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hsuper : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T →
      deriv (fun y ↦ deriv (fun z ↦ u z t) y) x ≤ deriv (fun τ ↦ u x τ) t)
    (hneum : ∀ ⦃t⦄, t ∈ Set.Ioo 0 T → 0 < s t →
      ∃ ux₀, HasDerivWithinAt (fun x ↦ u x t) ux₀ (Set.Icc 0 (s t)) 0 ∧ ux₀ ≤ 0)
    (hbdry : ∀ ⦃x t⦄, (x, t) ∈ movingHeatRightBottomBoundary s T → m ≤ u x t) :
    ∀ ⦃x t⦄, (x, t) ∈ movingHeatSlab s T → m ≤ u x t := by
  have hlt : ∀ ⦃x t⦄, (x, t) ∈ movingHeatSlab s T → t < T → m ≤ u x t := by
    intro x t hp htT
    rcases (mem_movingHeatSlab_iff.mp hp).1.eq_or_lt with h0 | ht_pos
    · exact hbdry (mem_movingHeatRightBottomBoundary_iff.mpr
        ⟨(mem_movingHeatSlab_iff.mp hp).1, (mem_movingHeatSlab_iff.mp hp).2.1,
          (mem_movingHeatSlab_iff.mp hp).2.2.1, (mem_movingHeatSlab_iff.mp hp).2.2.2,
          Or.inl h0.symm⟩)
    obtain ⟨t_max, _, ht_max⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (ht_pos.le.trans htT.le)) hs_cont
    let C : ℝ := t + max (s t_max) 0 + 1
    have hC_pos : 0 < C := by
      have hmax0 : 0 ≤ max (s t_max) 0 := le_max_right _ _
      linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    suffices h : m - ε ≤ u x t by linarith
    let δ : ℝ := ε / C
    have hδ_pos : 0 < δ := div_pos hε hC_pos
    have hslab_sub : movingHeatSlab s t ⊆ movingHeatSlab s T :=
      movingHeatSlab_mono_time htT.le
    have hs_t : ContinuousOn s (Set.Icc 0 t) :=
      hs_cont.mono (Set.Icc_subset_Icc_right htT.le)
    have hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2 + δ * (p.2 - p.1))
        (movingHeatSlab s t) := by
      have h1 : ContinuousOn
          (fun p : ℝ × ℝ ↦ Function.uncurry u p + δ * (p.2 - p.1))
          (movingHeatSlab s t) :=
        (hu_cont.mono hslab_sub).add
          (continuousOn_const.mul (continuousOn_snd.sub continuousOn_fst))
      simpa [Function.uncurry] using h1
    have hxt_slab : (x, t) ∈ movingHeatSlab s t :=
      mem_movingHeatSlab_iff.mpr ⟨ht_pos.le, le_rfl,
        (mem_movingHeatSlab_iff.mp hp).2.2.1, (mem_movingHeatSlab_iff.mp hp).2.2.2⟩
    obtain ⟨⟨x₀, t₀⟩, hp₀_slab, hmin⟩ :=
      (isCompact_movingHeatSlab hs_t).exists_isMinOn ⟨(x, t), hxt_slab⟩ hw_cont
    have hp₀_T : (x₀, t₀) ∈ movingHeatSlab s T := hslab_sub hp₀_slab
    have ht₀_T : t₀ < T := (mem_movingHeatSlab_iff.mp hp₀_slab).2.1.trans_lt htT
    have hm_le : m ≤ u x₀ t₀ := by
      rcases mem_movingHeatOpen_or_boundary_of_mem_movingHeatSlab hp₀_T ht₀_T with
          hp₀_open | hp₀_bdry
      · exfalso
        have hmax : IsMaxOn (fun p : ℝ × ℝ ↦ (-u p.1 p.2) + (-δ) * p.2 + δ * p.1)
            (movingHeatSlab s t) (x₀, t₀) := isMaxOn_iff.mpr fun p hpmem ↦ by
          have hle := isMinOn_iff.mp hmin p hpmem
          linarith
        have hneg := neg_le_zero_of_isMaxOn_add_affine (u := fun y τ ↦ -u y τ) hs_cont
          (hu_diff hp₀_open).neg (hu_cd hp₀_open).neg hp₀_open
          (mem_movingHeatSlab_iff.mp hp₀_slab).2.1 hmax
        rw [deriv.fun_neg, deriv_deriv_neg_eq] at hneg
        linarith [hsuper hp₀_open]
      · have hp₀_s := mem_movingHeatSlab_iff.mp hp₀_T
        have hrbb : t₀ = 0 ∨ x₀ = s t₀ → m ≤ u x₀ t₀ := fun h ↦
          hbdry (mem_movingHeatRightBottomBoundary_iff.mpr
            ⟨hp₀_s.1, hp₀_s.2.1, hp₀_s.2.2.1, hp₀_s.2.2.2, h⟩)
        rcases (mem_movingHeatBoundary_iff.mp hp₀_bdry).2.2.2.2 with h0 | hx0 | hxs
        · exact hrbb (Or.inl h0)
        · by_cases ht₀_0 : t₀ = 0
          · exact hrbb (Or.inl ht₀_0)
          · by_cases hxs₀ : x₀ = s t₀
            · exact hrbb (Or.inr hxs₀)
            · exfalso
              have ht₀_Ioo : t₀ ∈ Set.Ioo 0 T :=
                ⟨lt_of_le_of_ne hp₀_s.1 (Ne.symm ht₀_0), ht₀_T⟩
              have hs_pos : 0 < s t₀ := by
                have h0s : 0 ≤ s t₀ := hx0 ▸ hp₀_s.2.2.2
                exact lt_of_le_of_ne h0s (fun h ↦ hxs₀ (hx0.trans h))
              obtain ⟨ux₀, hux₀, hux₀_le⟩ := hneum ht₀_Ioo hs_pos
              have hderiv_lin : HasDerivAt (fun y : ℝ ↦ δ * (t₀ - y)) (-δ) 0 := by
                have hsub_y : HasDerivAt (fun y : ℝ ↦ t₀ - y) (-1) 0 := by
                  simpa using (hasDerivAt_id (0 : ℝ)).const_sub t₀
                simpa using hsub_y.const_mul δ
              have hderiv_w : HasDerivWithinAt (fun y ↦ u y t₀ + δ * (t₀ - y))
                  (ux₀ + (-δ)) (Set.Icc 0 (s t₀)) 0 := by
                have hux₀' : HasDerivWithinAt (fun y ↦ u y t₀) ux₀ (Set.Icc 0 (s t₀)) 0 := hux₀
                exact hux₀'.add hderiv_lin.hasDerivWithinAt
              have hmin_x : ∀ y ∈ Set.Icc 0 (s t₀),
                  u 0 t₀ + δ * (t₀ - 0) ≤ u y t₀ + δ * (t₀ - y) := by
                intro y hy
                have hy_slab : (y, t₀) ∈ movingHeatSlab s t :=
                  mem_movingHeatSlab_iff.mpr
                    ⟨(mem_movingHeatSlab_iff.mp hp₀_slab).1,
                      (mem_movingHeatSlab_iff.mp hp₀_slab).2.1, hy.1, hy.2⟩
                have hmin_y := isMinOn_iff.mp hmin (y, t₀) hy_slab
                rwa [hx0] at hmin_y
              have hnonneg :=
                hasDerivWithinAt_zero_nonneg_of_le_on_Icc hs_pos hmin_x hderiv_w
              linarith
        · exact hrbb (Or.inr hxs)
    have hmin_xt : u x₀ t₀ + δ * (t₀ - x₀) ≤ u x t + δ * (t - x) :=
      isMinOn_iff.mp hmin (x, t) hxt_slab
    have hp₀_s := mem_movingHeatSlab_iff.mp hp₀_T
    have hxp_s := mem_movingHeatSlab_iff.mp hp
    have hx₀_le_max : x₀ ≤ max (s t_max) 0 :=
      hp₀_s.2.2.2.trans ((ht_max ⟨hp₀_s.1, hp₀_s.2.1⟩).trans (le_max_left _ _))
    have hdiff_le : (t - x) - (t₀ - x₀) ≤ C := by
      have hx_nonneg : 0 ≤ x := hxp_s.2.2.1
      have ht₀_nonneg : 0 ≤ t₀ := hp₀_s.1
      dsimp only [C]
      linarith
    have hδC : δ * C = ε := div_mul_cancel₀ ε hC_pos.ne'
    have hmul_le : δ * ((t - x) - (t₀ - x₀)) ≤ ε := by
      calc δ * ((t - x) - (t₀ - x₀)) ≤ δ * C :=
            mul_le_mul_of_nonneg_left hdiff_le hδ_pos.le
        _ = ε := hδC
    linarith
  intro x t hp
  rcases (mem_movingHeatSlab_iff.mp hp).2.1.lt_or_eq with ht_lt | rfl
  · exact hlt hp ht_lt
  rcases (mem_movingHeatSlab_iff.mp hp).1.eq_or_lt with h0 | hT_pos
  · exact hbdry (mem_movingHeatRightBottomBoundary_iff.mpr
      ⟨(mem_movingHeatSlab_iff.mp hp).1, (mem_movingHeatSlab_iff.mp hp).2.1,
        (mem_movingHeatSlab_iff.mp hp).2.2.1, (mem_movingHeatSlab_iff.mp hp).2.2.2,
        Or.inl h0.symm⟩)
  rcases (mem_movingHeatSlab_iff.mp hp).2.2.2.eq_or_lt with hxs | hx_lt
  · exact hbdry (mem_movingHeatRightBottomBoundary_iff.mpr
      ⟨(mem_movingHeatSlab_iff.mp hp).1, (mem_movingHeatSlab_iff.mp hp).2.1,
        (mem_movingHeatSlab_iff.mp hp).2.2.1, (mem_movingHeatSlab_iff.mp hp).2.2.2,
        Or.inr hxs⟩)
  have hneg := le_at_top_of_lt_curve (u := fun y τ ↦ -u y τ) (m := -m) hT_pos hs_cont
    hu_cont.neg (mem_movingHeatSlab_iff.mp hp).2.2.1 hx_lt
    fun τ hτ hslab ↦ neg_le_neg (hlt hslab hτ.2)
  exact neg_le_neg_iff.mp hneg

end Neumann
end MovingBoundaryHeat
end
