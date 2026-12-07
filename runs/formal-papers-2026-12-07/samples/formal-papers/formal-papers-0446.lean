public section

namespace Papers.arxiv_2301_00701

open Asymptotics Filter MeasureTheory Set Topology

open scoped InnerProductSpace NNReal

section QuarticWitnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem hasGradientAt_quartic_norm (z : H) :
    HasGradientAt (fun u : H ↦ (1 / 4 : ℝ) * ‖u‖ ^ 4) (‖z‖ ^ 2 • z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let g : H → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
  have hg : HasFDerivAt g (InnerProductSpace.toDual ℝ H z) z :=
    (hasGradientAt_half_norm_sq z).hasFDerivAt
  have hprod := hg.fun_mul hg
  have hfun : (fun u : H ↦ g u * g u) = fun u : H ↦ (1 / 4 : ℝ) * ‖u‖ ^ 4 := by
    ext u
    dsimp only [g]
    ring
  rw [hfun] at hprod
  convert hprod using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, add_apply, smul_apply, inner_smul_left,
    RCLike.conj_to_real, smul_eq_mul, g]
  ring

end QuarticWitnesses
end Papers.arxiv_2301_00701
end
