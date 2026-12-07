public section

open Filter Asymptotics

open scoped Topology Real

namespace Papers.arxiv_1908_00839

theorem sinc_deriv2_le_zero {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    deriv (deriv Real.sinc) x ≤ 0 := by
  have heq : deriv Real.sinc =ᶠ[𝓝 x] fun y ↦ (y * Real.cos y - Real.sin y) / y ^ 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds hx.1] with y hy
    exact sinc_deriv_eq (ne_of_gt hy)
  have hnum : HasDerivAt (fun y : ℝ ↦ y * Real.cos y - Real.sin y) (-x * Real.sin x) x := by
    have hm := (hasDerivAt_id' x).fun_mul (Real.hasDerivAt_cos x)
    convert hm.fun_sub (Real.hasDerivAt_sin x) using 1
    ring
  have hden : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hd : HasDerivAt (fun y : ℝ ↦ (y * Real.cos y - Real.sin y) / y ^ 2)
      (((-x * Real.sin x) * x ^ 2 - (x * Real.cos x - Real.sin x) * (2 * x)) / (x ^ 2) ^ 2) x :=
    hnum.div hden (pow_ne_zero 2 hx.1.ne')
  have hd_simp :
      ((-x * Real.sin x) * x ^ 2 - (x * Real.cos x - Real.sin x) * (2 * x)) / (x ^ 2) ^ 2 =
        ((2 - x ^ 2) * Real.sin x - 2 * x * Real.cos x) / x ^ 3 := by
    field_simp [hx.1.ne']
    ring
  let g : ℝ → ℝ := fun t ↦ (2 - t ^ 2) * Real.sin t - 2 * t * Real.cos t
  have hg_cont : ContinuousOn g (Set.Icc 0 (π / 2)) := by
    have hc : Continuous g := by fun_prop
    exact hc.continuousOn
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (-t ^ 2 * Real.cos t) t := fun t ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ (2 - y ^ 2) * Real.sin y)
        ((-2 * t) * Real.sin t + (2 - t ^ 2) * Real.cos t) t := by
      have hp : HasDerivAt (fun y : ℝ ↦ 2 - y ^ 2) (-2 * t) t := by
        simpa using (hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_pow 2 t)
      exact hp.fun_mul (Real.hasDerivAt_sin t)
    have h2 : HasDerivAt (fun y : ℝ ↦ 2 * y * Real.cos y)
        (2 * Real.cos t + 2 * t * (-Real.sin t)) t := by
      have hl : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 t := by
        simpa using (hasDerivAt_id' t).const_mul 2
      simpa using hl.fun_mul (Real.hasDerivAt_cos t)
    convert h1.fun_sub h2 using 1
    ring
  have hg_nonpos : ∀ t ∈ interior (Set.Icc 0 (π / 2)), deriv g t ≤ 0 := fun t ht ↦ by
    rw [interior_Icc] at ht
    rw [(hg_deriv t).deriv]
    have hcos : 0 ≤ Real.cos t :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩).le
    have hsq : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith
  have hg_anti : AntitoneOn g (Set.Icc 0 (π / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 (π / 2)) hg_cont
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) hg_nonpos
  have hg0 : g 0 = 0 := by simp [g]
  have hgx : g x ≤ 0 := by
    have h0mem : (0 : ℝ) ∈ Set.Icc 0 (π / 2) := Set.left_mem_Icc.2 (half_pos Real.pi_pos).le
    have hle := hg_anti h0mem (Set.Ioo_subset_Icc_self hx) hx.1.le
    linarith [hg0]
  rw [heq.deriv_eq, hd.deriv, hd_simp]
  exact div_nonpos_of_nonpos_of_nonneg hgx (pow_pos hx.1 3).le

end Papers.arxiv_1908_00839
end
