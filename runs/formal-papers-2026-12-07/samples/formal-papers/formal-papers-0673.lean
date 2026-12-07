public section

noncomputable section

open Metric Filter

open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2512_11916

theorem inner_fderiv_stereoInvAmbient (D : ℕ) (u v w : EuclideanSpace ℝ (Fin D)) :
    ⟪fderiv ℝ (stereoInvAmbient D) u v, fderiv ℝ (stereoInvAmbient D) u w⟫_ℝ =
      (4 / (‖u‖ ^ 2 + 1) ^ 2) * ⟪v, w⟫_ℝ := by
  have hpos : 0 < ‖u‖ ^ 2 + 1 := by positivity
  rw [fderiv_stereoInvAmbient_apply, fderiv_stereoInvAmbient_apply]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_equatorialEmbed, inner_equatorialEmbed_northPole, inner_northPole_equatorialEmbed,
    inner_northPole_self]
  rw [real_inner_self_eq_norm_sq u, real_inner_comm v u, real_inner_comm w u]
  field_simp; ring

end Papers.arxiv_2512_11916
end
end
