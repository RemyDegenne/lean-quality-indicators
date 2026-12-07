public section

namespace Papers.arxiv_2512_14015

open scoped Matrix Matrix.Norms.Operator Topology

open PaperLib

theorem riccati_unique_and_posDef {n : ℕ} {α β : Fin n → ℝ} {γ : Fin n → ℂ} {μ : Fin n → ℝ}
    {H : ℝ → Matrix (Fin n) (Fin n) ℝ} (hH : Continuous H)
    (hD : (diffusionDiffMatrix α β γ).PosSemidef)
    {G : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hG0 : (G 0).PosDef)
    (hG_ode : ∀ t, 0 ≤ t →
      HasDerivAt G
        ((gammaTwoMatrix γ + lambShiftTildeMatrix μ - (hamiltonianCMatrix (H t))ᵀ) * G t +
          G t * (gammaTwoMatrix γ + lambShiftTildeMatrix μ - hamiltonianCMatrix (H t)) +
          G t * (gammaOneMatrix γ - diffusionBMatrix α β) * G t) t) :
    ∀ t, 0 ≤ t →
      G t = invCovEvolution α β γ μ H (G 0)⁻¹ t ∧
      ((G t).IsSymm ∧ (G t).PosDef) ∧
      HasDerivAt (fun s ↦ (G s)⁻¹)
        (-(G t)⁻¹ * (gammaTwoMatrix γ + lambShiftTildeMatrix μ - (hamiltonianCMatrix (H t))ᵀ) -
          (gammaTwoMatrix γ + lambShiftTildeMatrix μ - hamiltonianCMatrix (H t)) * (G t)⁻¹ -
          (gammaOneMatrix γ - diffusionBMatrix α β)) t := by
  let Gtilde : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    invCovEvolution α β γ μ H (G 0)⁻¹
  have hS0 : (G 0)⁻¹.PosDef := hG0.inv
  have hGtilde_ode : ∀ s, 0 ≤ s →
      HasDerivAt Gtilde
        ((gammaTwoMatrix γ + lambShiftTildeMatrix μ - (hamiltonianCMatrix (H s))ᵀ) * Gtilde s +
          Gtilde s * (gammaTwoMatrix γ + lambShiftTildeMatrix μ - hamiltonianCMatrix (H s)) +
          Gtilde s * (gammaOneMatrix γ - diffusionBMatrix α β) * Gtilde s) s :=
    fun s hs ↦ hasDerivAt_invCovEvolution μ hH hS0 hD hs
  have hGtilde0 : Gtilde 0 = G 0 := by
    simp only [Gtilde, invCovEvolution_zero]
    exact Matrix.nonsing_inv_nonsing_inv (G 0) ((Matrix.isUnit_iff_isUnit_det _).mp hG0.isUnit)
  have huniq : ∀ T, 0 ≤ T → G T = Gtilde T := by
    intro T hT
    let I : Set ℝ := Set.Icc 0 T
    let E : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fun s ↦ G s - Gtilde s
    let A_R : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      fun s ↦ gammaTwoMatrix γ + lambShiftTildeMatrix μ - hamiltonianCMatrix (H s)
    let A_RT : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      fun s ↦ gammaTwoMatrix γ + lambShiftTildeMatrix μ - (hamiltonianCMatrix (H s))ᵀ
    let D_R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      gammaOneMatrix γ - diffusionBMatrix α β
    have hE_deriv : ∀ s ∈ I,
        HasDerivWithinAt E
          (A_RT s * E s + E s * A_R s + E s * D_R * G s + Gtilde s * D_R * E s) I s := by
      intro s hs
      have hd := ((hG_ode s hs.1).sub (hGtilde_ode s hs.1)).hasDerivWithinAt (s := I)
      refine hd.congr_deriv ?_
      change A_RT s * G s + G s * A_R s + G s * D_R * G s -
          (A_RT s * Gtilde s + Gtilde s * A_R s + Gtilde s * D_R * Gtilde s) =
        A_RT s * (G s - Gtilde s) + (G s - Gtilde s) * A_R s +
          (G s - Gtilde s) * D_R * G s + Gtilde s * D_R * (G s - Gtilde s)
      noncomm_ring
    have hA_R_cont : Continuous A_R :=
      (continuous_const.add continuous_const).sub (continuous_hamiltonianCMatrix hH)
    have hA_RT_cont : Continuous A_RT :=
      (continuous_const.add continuous_const).sub
        (continuous_hamiltonianCMatrix hH).matrix_transpose
    have hcomp : IsCompact I := isCompact_Icc
    obtain ⟨M₁, hM₁⟩ := hcomp.exists_bound_of_continuousOn
      (f := G) (fun s hs ↦ (hG_ode s hs.1).continuousAt.continuousWithinAt)
    obtain ⟨M₂, hM₂⟩ := hcomp.exists_bound_of_continuousOn
      (f := Gtilde) (fun s hs ↦ (hGtilde_ode s hs.1).continuousAt.continuousWithinAt)
    obtain ⟨M₃, hM₃⟩ := hcomp.exists_bound_of_continuousOn
      (continuous_to_linftyOp hA_R_cont).continuousOn
    obtain ⟨M₄, hM₄⟩ := hcomp.exists_bound_of_continuousOn
      (continuous_to_linftyOp hA_RT_cont).continuousOn
    let K : ℝ := max M₄ 0 + max M₃ 0 + ‖D_R‖ * max M₁ 0 + max M₂ 0 * ‖D_R‖
    have hK_nonneg : 0 ≤ K := by positivity
    have hbound : ∀ s ∈ I,
        ‖A_RT s * E s + E s * A_R s + E s * D_R * G s + Gtilde s * D_R * E s‖ ≤
          K * ‖E s‖ + 0 := by
      intro s hs
      have h1 : ‖G s‖ ≤ max M₁ 0 := (hM₁ s hs).trans (le_max_left _ _)
      have h2 : ‖Gtilde s‖ ≤ max M₂ 0 := (hM₂ s hs).trans (le_max_left _ _)
      have h3 : ‖A_R s‖ ≤ max M₃ 0 := (hM₃ s hs).trans (le_max_left _ _)
      have h4 : ‖A_RT s‖ ≤ max M₄ 0 := (hM₄ s hs).trans (le_max_left _ _)
      have ht1 : ‖A_RT s * E s‖ ≤ max M₄ 0 * ‖E s‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
      have ht2 : ‖E s * A_R s‖ ≤ max M₃ 0 * ‖E s‖ := by
        rw [mul_comm (max M₃ 0)]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
      have ht3 : ‖E s * D_R * G s‖ ≤ (‖D_R‖ * max M₁ 0) * ‖E s‖ := by
        have h := (norm_mul_le (E s * D_R) (G s)).trans <|
          mul_le_mul (norm_mul_le (E s) D_R) h1 (norm_nonneg _) (by positivity)
        linarith
      have ht4 : ‖Gtilde s * D_R * E s‖ ≤ (max M₂ 0 * ‖D_R‖) * ‖E s‖ :=
        (norm_mul_le _ _).trans <| mul_le_mul_of_nonneg_right
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) (norm_nonneg _)
      have hs1 := norm_add_le (A_RT s * E s + E s * A_R s + E s * D_R * G s) (Gtilde s * D_R * E s)
      have hs2 := norm_add_le (A_RT s * E s + E s * A_R s) (E s * D_R * G s)
      have hs3 := norm_add_le (A_RT s * E s) (E s * A_R s)
      have hK_eq : max M₄ 0 * ‖E s‖ + max M₃ 0 * ‖E s‖ +
          (‖D_R‖ * max M₁ 0) * ‖E s‖ + (max M₂ 0 * ‖D_R‖) * ‖E s‖ = K * ‖E s‖ + 0 := by
        simp only [K]; ring
      linarith
    have hE0 : ‖E 0‖ ≤ 0 := by simp [E, hGtilde0]
    have hgron := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
      (⟨le_rfl, hT⟩ : (0 : ℝ) ∈ I) hE_deriv hE0 hbound T ⟨hT, le_rfl⟩
    have hgb : gronwallBound 0 K 0 |T - 0| ≤ 0 := by
      simpa using TauCeti.gronwallBound_zero_le_mul_exp (x := |T - 0|) hK_nonneg le_rfl
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (hgron.trans hgb) (norm_nonneg _)))
  intro t ht
  have heq : G t = Gtilde t := huniq t ht
  have hpd : (G t).PosDef := heq ▸ posDef_invCovEvolution μ hH hS0 hD ht
  refine ⟨heq, ⟨Matrix.isHermitian_iff_isSymm.mp hpd.isHermitian, hpd⟩, ?_⟩
  refine (hasDerivAt_inv_of_posDef (hG_ode t ht) hpd).congr_deriv ?_
  have hdet : IsUnit (G t).det := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  have hL : (G t)⁻¹ * G t = 1 := Matrix.nonsing_inv_mul _ hdet
  have hR : G t * (G t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  set A_R := gammaTwoMatrix γ + lambShiftTildeMatrix μ - hamiltonianCMatrix (H t)
  set A_RT := gammaTwoMatrix γ + lambShiftTildeMatrix μ - (hamiltonianCMatrix (H t))ᵀ
  set D_R := gammaOneMatrix γ - diffusionBMatrix α β
  calc -(G t)⁻¹ * (A_RT * G t + G t * A_R + G t * D_R * G t) * (G t)⁻¹
      = -(G t)⁻¹ * A_RT * (G t * (G t)⁻¹) - ((G t)⁻¹ * G t) * A_R * (G t)⁻¹ -
          ((G t)⁻¹ * G t) * D_R * (G t * (G t)⁻¹) := by noncomm_ring
    _ = -(G t)⁻¹ * A_RT - A_R * (G t)⁻¹ - D_R := by simp only [hL, hR, mul_one, one_mul]

end Papers.arxiv_2512_14015
end
