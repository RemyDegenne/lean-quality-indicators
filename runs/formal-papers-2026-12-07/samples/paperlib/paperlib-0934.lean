@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set Topology PaperLib.Analysis.PDE

open PaperLib.Analysis.PDE.PrimitiveEquations

open scoped ENNReal NNReal RealInnerProductSpace

section FiniteSupportH1Product

theorem convect3DCoeff_h1_bound_h2_h2 {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {N : ℕ} {uh : Fin 2 → Mode3 → ℂ} {u3 g : Mode3 → ℂ}
    (huh_supp : ∀ i k, k ∉ modeBox N → uh i k = 0) (hu3_supp : ∀ k, k ∉ modeBox N → u3 k = 0)
    (hg_supp : ∀ k, k ∉ modeBox N → g k = 0)
    (huh_herm : ∀ i k, uh i (-k) = starRingEnd ℂ (uh i k))
    (hu3_herm : ∀ k, u3 (-k) = starRingEnd ℂ (u3 k))
    (hg_herm : ∀ k, g (-k) = starRingEnd ℂ (g k)) :
    (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2) ≤
      3 * h1ProdConst L₁ L₂ h *
        ((∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖uh 0 k‖ ^ 2) +
          (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖uh 1 k‖ ^ 2) +
          (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖u3 k‖ ^ 2)) *
        (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) := by
  have hdg_le : ∀ j : Fin 3,
      (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖fourierDerivCoeff L₁ L₂ h j g k‖ ^ 2) ≤
        ∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2 := fun j ↦ by
    have hs1 : Summable fun k ↦ modeWeight L₁ L₂ h 1 k * ‖fourierDerivCoeff L₁ L₂ h j g k‖ ^ 2 :=
      summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by
        simp [fourierDerivCoeff_def, hg_supp k hk]
    refine hs1.tsum_le_tsum (fun k ↦ ?_) (summable_modeWeight_of_finSupport 2 hg_supp)
    rw [norm_fourierDerivCoeff, mul_pow, sq_abs]
    have hfq : modeFreq L₁ L₂ h k j ^ 2 ≤ modeFreqSq L₁ L₂ h k := by
      rw [modeFreqSq_def]; exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hmw : modeWeight L₁ L₂ h 1 k * modeFreq L₁ L₂ h k j ^ 2 ≤ modeWeight L₁ L₂ h 2 k := by
      simp only [modeWeight_def]; nlinarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]
    have hm := mul_le_mul_of_nonneg_right hmw (sq_nonneg ‖g k‖)
    ring_nf at hm ⊢; linarith only [hm]
  have hcomp : ∀ (f : Mode3 → ℂ) (j : Fin 3),
      (∀ k, k ∉ modeBox N → f k = 0) → (∀ k, f (-k) = starRingEnd ℂ (f k)) →
      Summable (fun k ↦ modeWeight L₁ L₂ h 1 k *
          ‖fourierConv f (fourierDerivCoeff L₁ L₂ h j g) k‖ ^ 2) ∧
        (∑' k : Mode3, modeWeight L₁ L₂ h 1 k *
          ‖fourierConv f (fourierDerivCoeff L₁ L₂ h j g) k‖ ^ 2) ≤
          h1ProdConst L₁ L₂ h * (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖f k‖ ^ 2) *
            (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖g k‖ ^ 2) := fun f j hfs hfh ↦ by
    have hd_supp : ∀ k, k ∉ modeBox N → fourierDerivCoeff L₁ L₂ h j g k = 0 := fun k hk ↦ by
      simp [fourierDerivCoeff_def, hg_supp k hk]
    have hconv_supp : ∀ k, k ∉ modeBox (2 * N) →
        fourierConv f (fourierDerivCoeff L₁ L₂ h j g) k = 0 :=
      fun _ hk ↦ fourierConv_eq_zero_of_not_mem_two hfs hd_supp hk
    refine ⟨summable_modeWeight_of_finSupport 1 hconv_supp, ?_⟩
    have h1 := fourierConv_h1_bound_h2_h1 hL₁ hL₂ hh hfs hd_supp hfh
      (fourierDerivCoeff_herm j hg_herm)
    exact h1.trans (mul_le_mul_of_nonneg_left (hdg_le j)
      (mul_nonneg (h1ProdConst_nonneg hL₁ hL₂ hh)
        (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))))
  have hb0 := hcomp (uh 0) 0 (huh_supp 0) (huh_herm 0)
  have hb1 := hcomp (uh 1) 1 (huh_supp 1) (huh_herm 1)
  have hb2 := hcomp u3 2 hu3_supp hu3_herm
  have hpt : ∀ k, modeWeight L₁ L₂ h 1 k * ‖convect3DCoeff L₁ L₂ h uh u3 g k‖ ^ 2 ≤
      3 * (modeWeight L₁ L₂ h 1 k * ‖fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) k‖ ^ 2 +
        modeWeight L₁ L₂ h 1 k * ‖fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g) k‖ ^ 2 +
        modeWeight L₁ L₂ h 1 k * ‖fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) k‖ ^ 2) := by
    intro k; rw [convect3DCoeff_def]
    have h3 := norm_add3_sq_le
      (fourierConv (uh 0) (fourierDerivCoeff L₁ L₂ h 0 g) k)
      (fourierConv (uh 1) (fourierDerivCoeff L₁ L₂ h 1 g) k)
      (fourierConv u3 (fourierDerivCoeff L₁ L₂ h 2 g) k)
    linarith only [mul_le_mul_of_nonneg_left h3
      (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 1 k).le]
  have hdom := ((hb0.1.add hb1.1).add hb2.1).mul_left 3
  have hs := Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _))
    hpt hdom
  have hle := hs.tsum_le_tsum hpt hdom
  rw [tsum_mul_left, (hb0.1.add hb1.1).tsum_add hb2.1, hb0.1.tsum_add hb1.1] at hle
  linarith only [hle, hb0.2, hb1.2, hb2.2]

end FiniteSupportH1Product
end TauCeti.PDE
end
end
