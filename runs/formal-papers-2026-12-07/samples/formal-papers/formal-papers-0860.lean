@[expose] public section

open Filter MeasureTheory Set

open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2504_00618

namespace Dynamics

section DcRepresentationAndApproximation

theorem exists_dc_decomp_of_contDiffOn_isCompact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {U K : Set E} (hU : IsOpen U) (hKcomp : IsCompact K)
    (hKconv : Convex ℝ K) (hKU : K ⊆ U) (hf : ContDiffOn ℝ 2 f U) :
    ∃ (M : ℝ), 0 ≤ M ∧ ∃ g h : E → ℝ,
      (∀ x, f x = g x - h x) ∧
      (∀ x, h x = (M / 2) * ‖x‖ ^ 2) ∧
      ConvexOn ℝ K g ∧
      ConvexOn ℝ Set.univ h ∧
      ContDiffOn ℝ 2 g U ∧
      ContDiffOn ℝ 2 h Set.univ := by
  have hcont2 : ContinuousOn (iteratedFDeriv ℝ 2 f) K :=
    (ContinuousOn.continuousOn_iteratedFDeriv hf hU (le_refl 2)).mono hKU
  obtain ⟨M₀, hM₀⟩ := hKcomp.exists_bound_of_continuousOn hcont2
  let M : ℝ := max 0 M₀
  have hM_nonneg : 0 ≤ M := le_max_left 0 M₀
  have hM_bound : ∀ z ∈ K, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M := fun z hz ↦
    (hM₀ z hz).trans (le_max_right 0 M₀)
  let h : E → ℝ := fun x ↦ (M / 2) * ‖x‖ ^ 2
  let g : E → ℝ := fun x ↦ f x + h x
  have hnorm_c2 : ContDiff ℝ 2 (fun x : E ↦ ‖x‖ ^ 2) := by
    have hsq : (fun x : E ↦ ‖x‖ ^ 2) = fun x : E ↦ ⟪x, x⟫ :=
      funext fun x ↦ (real_inner_self_eq_norm_sq x).symm
    rw [hsq]
    exact (contDiff_id (n := 2)).inner ℝ (contDiff_id (n := 2))
  have hh_c2 : ContDiff ℝ 2 h := contDiff_const.mul hnorm_c2
  have hg_conv : ConvexOn ℝ K g := by
    refine ⟨hKconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    let z : E := a • x + b • y
    have hz : z ∈ K := hKconv hx hy ha hb hab
    have hrem : ∀ w ∈ K, 0 ≤ g w - g z - (fderiv ℝ f z (w - z) + M * ⟪z, w - z⟫) := fun w hw ↦ by
      have htb :=
        (abs_le.mp (taylorRemainder_bound_of_contDiffOn hU hKconv hKU hf hM_bound hw hz)).1
      have hnorm : ‖w‖ ^ 2 = ‖z‖ ^ 2 + 2 * ⟪z, w - z⟫ + ‖w - z‖ ^ 2 := by
        have hsq := norm_add_sq_real z (w - z)
        rw [add_sub_cancel] at hsq
        linarith
      simp only [g, h]
      rw [hnorm]
      linarith
    have hwx := hrem x hx
    have hwy := hrem y hy
    have hlin : a • (x - z) + b • (y - z) = 0 := by
      calc a • (x - z) + b • (y - z) = (a • x + b • y) - (a + b) • z := by module
        _ = z - z := by rw [hab, one_smul]
        _ = 0 := sub_self z
    have hfderiv_zero : a * fderiv ℝ f z (x - z) + b * fderiv ℝ f z (y - z) = 0 := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add, hlin, map_zero]
    have hinner_zero : a * (M * ⟪z, x - z⟫) + b * (M * ⟪z, y - z⟫) = 0 := by
      calc a * (M * ⟪z, x - z⟫) + b * (M * ⟪z, y - z⟫)
          = M * ⟪z, a • (x - z) + b • (y - z)⟫ := by
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
        _ = 0 := by rw [hlin, inner_zero_right, mul_zero]
    have hgz : g z = a * g z + b * g z := by rw [← add_mul, hab, one_mul]
    simp only [smul_eq_mul]
    nlinarith
  exact ⟨M, hM_nonneg, g, h, fun x ↦ by simp [g], fun _ ↦ rfl, hg_conv,
    convexOn_half_mul_norm_sq hM_nonneg, hf.add (hh_c2.contDiffOn), hh_c2.contDiffOn⟩

end DcRepresentationAndApproximation
end Dynamics
end Papers.arxiv_2504_00618
end
