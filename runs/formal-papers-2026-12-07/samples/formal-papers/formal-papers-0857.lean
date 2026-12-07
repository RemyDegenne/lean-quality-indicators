public section

namespace Papers.lipics_ccc_2015_58

open Finset

open Cslib Cslib.BitString

open PaperLib.BooleanFunction

theorem isConst_of_isFourierSparse_one {n : ℕ} {g : (Fin n → Bool) → Bool}
    (hg : IsFourierSparse 1 (boolToRealFn g)) : ∃ b : Bool, g = fun _ ↦ b := by
  let f : (Fin n → Bool) → ℝ := boolToRealFn g
  have hsp : (fourierSupport f).card ≤ 1 := isFourierSparse_iff.mp hg
  have hzero : ∀ S : Finset (Fin n), S ≠ ∅ → fourierCoeff f S = 0 := by
    by_cases h0 : ∅ ∈ fourierSupport f
    · intro S hSne
      by_contra hS
      have hSm : S ∈ fourierSupport f := mem_fourierSupport.mpr hS
      exact hSne (Finset.card_le_one.mp hsp S hSm ∅ h0)
    · have hc0 : fourierCoeff f ∅ = 0 := by
        rw [mem_fourierSupport, not_not] at h0
        exact h0
      have hsq : ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 = fourierCoeff f ∅ := by
        rw [← expect_sq_eq_sum_fourierCoeff_sq, fourierCoeff_empty]
        congr 1
        ext x
        dsimp only [f]
        rw [boolToRealFn_apply]
        cases g x <;> norm_num
      rw [hc0] at hsq
      intro S _
      have hle : fourierCoeff f S ^ 2 ≤ 0 := by
        rw [← hsq]
        exact Finset.single_le_sum (fun T _ ↦ sq_nonneg (fourierCoeff f T)) (Finset.mem_univ S)
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  have hconst : ∀ x : Fin n → Bool, f x = f (fun _ ↦ false) := by
    have hval : ∀ x : Fin n → Bool, f x = fourierCoeff f ∅ := fun x ↦ by
      rw [← sum_fourierCoeff_mul_chi f x]
      calc ∑ S : Finset (Fin n), fourierCoeff f S * chi ℝ S x
          = fourierCoeff f ∅ * chi ℝ ∅ x := by
            refine Finset.sum_eq_single ∅ (fun S _ hSne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
            simp [hzero S hSne]
        _ = fourierCoeff f ∅ := by simp [chi_empty]
    intro x
    rw [hval x, hval (fun _ ↦ false)]
  refine ⟨g (fun _ ↦ false), funext fun x ↦ ?_⟩
  have hx := hconst x
  dsimp only [f] at hx
  rw [boolToRealFn_apply, boolToRealFn_apply] at hx
  cases hgx : g x <;> cases hg0 : g (fun _ ↦ false) <;> simp [hgx, hg0] at hx ⊢

end Papers.lipics_ccc_2015_58
end
