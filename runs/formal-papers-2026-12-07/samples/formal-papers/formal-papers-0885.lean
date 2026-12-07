public section

open Real Set

namespace Papers.arxiv_2605_29037

namespace FirstKindMeridianSurface

section FrameAndDerivatives

variable (S : FirstKindMeridianSurface)

theorem covDerivY_X_eq {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.covDerivY S.frameX u v = (deriv S.f u / S.f u) • S.frameY u v := by
  rw [covDerivY_def, partialV_def]
  have hfun : (fun t ↦ S.frameX u t) =
      fun t ↦ deriv S.f u • embedE31 (S.l t) + deriv S.g u • stdE1 := by
    ext t; rw [S.frameX_eq hu]
  have hd := ((hasDerivAt_const v (deriv S.f u)).fun_smul
    (hasDerivAt_embedE31 (S.differentiableAt_l hv).hasDerivAt)).fun_add
    (hasDerivAt_const v (deriv S.g u • stdE1))
  rw [hfun, hd.deriv]
  simp only [zero_smul, add_zero, ← sphereTangent_def, ← S.frameY_eq hu hv, smul_smul,
    div_eq_inv_mul]

end FrameAndDerivatives
end FirstKindMeridianSurface
end Papers.arxiv_2605_29037
end
