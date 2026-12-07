public section

open Filter Set TauCeti

open scoped NNReal ENNReal RealInnerProductSpace lp Topology

namespace NormedSpace

attribute [instance] BanachScale.normedAddCommGroup BanachScale.normedSpace
  BanachScale.completeSpace

attribute [instance] HilbertScale.normedAddCommGroup HilbertScale.innerProductSpace
  HilbertScale.completeSpace

attribute [instance] DecreasingBanachScale.normedAddCommGroup DecreasingBanachScale.normedSpace
  DecreasingBanachScale.completeSpace

section Witnesses

theorem exists_not_isGeneralizedLipschitz_euclidean.{u} (q : ℝ) :
    ∃ (B : BanachScale.{u} 0 1)
      (f : ∀ {α β : Set.Icc (0 : ℝ) 1}, α < β → B.space α → B.space β),
      IsScaleCompatible B B f ∧ ¬ IsGeneralizedLipschitz B B q f := by
  let B₀ := BanachScale.const 0 1 (EuclideanSpace ℝ (Fin 2))
  let f₀ : ∀ {α β : Set.Icc (0 : ℝ) 1}, α < β → B₀.space α → B₀.space β :=
    fun _ u ↦ (‖u‖ ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let B : BanachScale.{u} 0 1 := uliftBanachScale.{u} B₀
  let f : ∀ {α β : Set.Icc (0 : ℝ) 1}, α < β → B.space α → B.space β :=
    fun h x ↦ ULift.up.{u, 0} (f₀ h x.down)
  refine ⟨B, f, uliftBanachScale_isScaleCompatible.{u} (fun _ _ _ _ _ ↦ rfl), fun ⟨L, hL⟩ ↦ ?_⟩
  let α₀ : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let β₁ : Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  have h01 : α₀ < β₁ := zero_lt_one
  let R : ℝ := L + 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let u₀ : EuclideanSpace ℝ (Fin 2) := R • e₀
  let u : B.space α₀ := ULift.up.{u, 0} u₀
  have hbound : ‖f h01 u - f h01 (0 : B.space α₀)‖ ≤
      (L / ((β₁ : ℝ) - (α₀ : ℝ)) ^ (1 / q)) * ‖u - (0 : B.space α₀)‖ :=
    hL.norm_sub_le h01 u 0
  have hsub_u₀ : ‖u₀‖ = R := by
    dsimp only [u₀]
    rw [norm_smul, norm_euclideanSingle_zero_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith [hL.L_pos])]
  have hsub_u : ‖u‖ = R := by change ‖ULift.up.{u, 0} u₀‖ = R; rw [ULift.norm_up, hsub_u₀]
  have hf0 : f h01 (0 : B.space α₀) = 0 := by
    have hd : (f h01 (0 : B.space α₀)).down = (0 : EuclideanSpace ℝ (Fin 2)) := by
      change (‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) • e₀ = 0
      rw [norm_zero, zero_pow two_ne_zero, zero_smul]
    exact congrArg ULift.up.{u, 0} hd
  have hfu : ‖f h01 u‖ = R ^ 2 := by
    change ‖ULift.up.{u, 0} ((‖u₀‖ ^ 2) • e₀)‖ = R ^ 2
    rw [ULift.norm_up, hsub_u₀, norm_smul, norm_euclideanSingle_zero_one, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg R)]
  rw [hf0, sub_zero, hfu, show ‖u - (0 : B.space α₀)‖ = R by rw [sub_zero, hsub_u],
    show ((β₁ : ℝ) - (α₀ : ℝ)) ^ (1 / q) = 1 by rw [show (β₁ : ℝ) - (α₀ : ℝ) = 1 from sub_zero 1,
      Real.one_rpow],
    div_one] at hbound
  nlinarith [hL.L_pos]

end Witnesses
end NormedSpace
end
