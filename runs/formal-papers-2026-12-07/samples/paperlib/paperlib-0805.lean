public section

open PaperLib.Geometry.Hyperbolic

noncomputable section

open Filter Function Metric Set SpaceForm

open scoped RealInnerProductSpace Topology

namespace PaperLib.SpaceForm

section CosineConcavity

variable {n : ℕ} {c : ℝ}

theorem dist_geodesicRay_ge_sub_inner_of_sphere_ball {o A : Space n c} (hc : 0 < c)
    (v : Metric.sphere (0 : Space.TangentAt o) 1) {r : ℝ} (hr : 0 < r) (hA : A ≠ o)
    (hseg : ∀ τ ∈ Icc 0 r, dist (Space.geodesicRay o v τ) A < Real.pi / (2 * Real.sqrt c)) :
    dist o A - ⟪Space.unitDir o A, v.1⟫ * r ≤ dist (Space.geodesicRay o v r) A := by
  have hsc := Real.sqrt_pos.mpr hc
  obtain ⟨ht_lt_half, hAc⟩ := spherical_ball_dist_lt_half hc v hr hseg
  have hs_mem := inner_unitDir_mem_Icc v hA (fun _ ↦ hAc)
  by_cases hs_abs : |⟪Space.unitDir o A, v.1⟫| < 1
  · exact (dist_geodesicRay_gt_sub_inner_of_sphere_ball_strict hc v hr hA hseg hs_abs).le
  · have hs_eq : |⟪Space.unitDir o A, v.1⟫| = 1 :=
      le_antisymm (abs_le.mpr hs_mem) (not_lt.mp hs_abs)
    let u : Metric.sphere (0 : Space.TangentAt o) 1 :=
      ⟨Space.unitDir o A, mem_sphere_zero_iff_norm.mpr (Space.norm_unitDir hA (fun _ ↦ hAc))⟩
    have hAu : Space.geodesicRay o u (dist o A) = A :=
      Space.geodesicRay_unitDir_dist hA (fun _ ↦ hAc)
    rcases abs_eq zero_le_one |>.mp hs_eq with hs1 | hs_neg1
    · rw [hs1, one_mul]
      have hr_lt_pi := spherical_ray_lt_pi_div_sqrt_of_unitDir_eq hc v hr hA hseg hs1
      have htri := dist_triangle o (Space.geodesicRay o v r) A
      have hd_ray := Space.dist_geodesicRay_self o v hr.le (fun _ ↦ hr_lt_pi.le)
      linarith
    · rw [hs_neg1, neg_one_mul, sub_neg_eq_add]
      have hcos := Space.cos_sqrt_mul_dist_geodesicRay hc o v u r (dist o A)
      have hs_cos : Real.cos (InnerProductGeometry.angle (v : Space.TangentAt o) u.1) = -1 := by
        rw [InnerProductGeometry.angle_comm,
          ← InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
            (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere v)]
        exact hs_neg1
      have hcos_add : Real.cos (Real.sqrt c * dist (Space.geodesicRay o v r) A) =
          Real.cos (Real.sqrt c * r + Real.sqrt c * dist o A) := by
        rw [hAu, hs_cos] at hcos; rw [hcos, Real.cos_add]; ring
      have hsum_lt_half : Real.sqrt c * r + Real.sqrt c * dist o A < Real.pi / 2 := by
        by_contra hge; push Not at hge
        set τ₀ := Real.pi / (2 * Real.sqrt c) - dist o A
        have hτ₀_le : τ₀ ≤ r := by
          dsimp only [τ₀]; rw [sub_le_iff_le_add]
          have h1 : Real.sqrt c * (Real.pi / (2 * Real.sqrt c)) = Real.pi / 2 := by
            field_simp [hsc.ne']
          exact (mul_le_mul_iff_right₀ hsc).mp (by linarith)
        have hbad := hseg τ₀ ⟨(sub_pos.mpr ht_lt_half).le, hτ₀_le⟩
        have hcos0 := Space.cos_sqrt_mul_dist_geodesicRay hc o v u τ₀ (dist o A)
        have hsum0 : Real.sqrt c * τ₀ + Real.sqrt c * dist o A = Real.pi / 2 := by
          dsimp only [τ₀]; field_simp [hsc.ne']; ring
        have hcos0' : Real.cos (Real.sqrt c * dist (Space.geodesicRay o v τ₀) A) = 0 := by
          rw [hAu, hs_cos] at hcos0
          calc Real.cos (Real.sqrt c * dist (Space.geodesicRay o v τ₀) A)
              = Real.cos (Real.sqrt c * τ₀ + Real.sqrt c * dist o A) := by
                rw [hcos0, Real.cos_add]; ring
            _ = 0 := by rw [hsum0, Real.cos_pi_div_two]
        have h1 : Real.sqrt c * dist (Space.geodesicRay o v τ₀) A < Real.pi / 2 := by
          have := (lt_div_iff₀ (mul_pos two_pos hsc)).mp hbad; linarith
        have hnn0 := mul_nonneg hsc.le
          (dist_nonneg : 0 ≤ dist (Space.geodesicRay o v τ₀) A)
        have hpos_lhs : 0 < Real.cos (Real.sqrt c * dist (Space.geodesicRay o v τ₀) A) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
        linarith
      have hdist_sc_le : Real.sqrt c * dist (Space.geodesicRay o v r) A ≤ Real.pi := by
        rw [← (Space.sphereEquiv hc).dist_eq]
        exact (mul_le_mul_of_nonneg_left (SphereSpace.dist_le_pi_div_sqrt hc _ _) hsc.le).trans_eq
          (mul_div_cancel₀ _ hsc.ne')
      have hinj := Real.injOn_cos ⟨mul_nonneg hsc.le dist_nonneg, hdist_sc_le⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos_add
      have heq : dist (Space.geodesicRay o v r) A = dist o A + r :=
        mul_left_cancel₀ hsc.ne' (by linarith)
      exact heq.ge

end CosineConcavity
end PaperLib.SpaceForm
end
end
