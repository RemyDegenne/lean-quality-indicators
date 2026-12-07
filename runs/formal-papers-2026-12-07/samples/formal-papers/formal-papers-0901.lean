public section

namespace Papers.arxiv_2209_03573

open scoped BigOperators SimpleGraph

section RestrictionFourier

variable {n : ℕ}

theorem HasBalancedInfluences.hasSpectralDiscrepancy {d : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hε : 0 < ε) (h : HasBalancedInfluences d (ε / 2) f) : HasSpectralDiscrepancy d ε f := by
  rcases hasBalancedInfluences_iff.mp h with ⟨hf, hf0, hinf⟩
  refine hasSpectralDiscrepancy_iff.mpr ⟨hf, hf0, fun S z₀ hS ↦ ?_⟩
  rw [spectralMass_subcube_eq_expect_boolConv, two_zpow_card_sub_eq_inv_compl,
    Fintype.expect_eq_sum_div_card]
  have hcard : (Fintype.card (↥Sᶜ → ZMod 2) : ℝ) = (2 : ℝ) ^ Sᶜ.card := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_coe, Nat.cast_pow, Nat.cast_ofNat]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Sᶜ.card := by positivity
  rw [hcard, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ↥Sᶜ → ZMod 2)),
    fourierChar_zero_left, subcubeCombine_zero, hf.boolConv_self_zero, one_mul]
  have hdiff : (1 + ∑ v ∈ (Finset.univ : Finset (↥Sᶜ → ZMod 2)).erase 0,
        fourierChar v z₀ * boolConv f f (subcubeCombine S 0 v)) / (2 : ℝ) ^ Sᶜ.card -
      ((2 : ℝ) ^ Sᶜ.card)⁻¹ =
      (∑ v ∈ (Finset.univ : Finset (↥Sᶜ → ZMod 2)).erase 0,
        fourierChar v z₀ * boolConv f f (subcubeCombine S 0 v)) / (2 : ℝ) ^ Sᶜ.card := by
    have hne : ((2 : ℝ) ^ Sᶜ.card) ≠ 0 := hpos.ne'; field_simp; ring
  rw [hdiff, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  have hterm_le : ∀ v ∈ (Finset.univ : Finset (↥Sᶜ → ZMod 2)).erase 0,
      |fourierChar v z₀ * boolConv f f (subcubeCombine S 0 v)| ≤ ε := fun v hv ↦ by
    have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
    have hcomb0 : subcubeCombine S 0 v ≠ 0 := fun hc ↦ hv0 <| by
      ext ⟨i, hi⟩; simpa [Finset.mem_compl.mp hi] using congrFun hc i
    have hSc_le : Sᶜ.card ≤ d := by
      have hcompl := Finset.card_add_card_compl S; rw [Fintype.card_fin] at hcompl; omega
    have hnorm : hammingNorm (subcubeCombine S 0 v) ≤ d := by
      rw [hammingNorm_subcubeCombine_zero_left]
      exact (Finset.card_le_univ _).trans (by rw [Fintype.card_coe]; exact hSc_le)
    have hdir := hinf (subcubeCombine S 0 v) hcomb0 hnorm
    rw [abs_mul, abs_fourierChar, one_mul, hf.boolConv_self_eq_one_sub_two_dirInfluence]
    have heq : 1 - 2 * dirInfluence (subcubeCombine S 0 v) f =
        -(2 * (dirInfluence (subcubeCombine S 0 v) f - 1 / 2)) := by ring
    rw [heq, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have herase_card : (((Finset.univ : Finset (↥Sᶜ → ZMod 2)).erase 0).card : ℝ) ≤
      (2 : ℝ) ^ Sᶜ.card - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Nat.cast_sub Fintype.card_pos, hcard, Nat.cast_one]
  calc |∑ v ∈ (Finset.univ : Finset (↥Sᶜ → ZMod 2)).erase 0,
          fourierChar v z₀ * boolConv f f (subcubeCombine S 0 v)|
      ≤ ∑ v ∈ (Finset.univ : Finset (↥Sᶜ → ZMod 2)).erase 0,
          |fourierChar v z₀ * boolConv f f (subcubeCombine S 0 v)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ (Finset.univ : Finset (↥Sᶜ → ZMod 2)).erase 0, ε := Finset.sum_le_sum hterm_le
    _ = (((Finset.univ : Finset (↥Sᶜ → ZMod 2)).erase 0).card : ℝ) * ε := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 : ℝ) ^ Sᶜ.card - 1) * ε := mul_le_mul_of_nonneg_right herase_card hε.le
    _ < ε * (2 : ℝ) ^ Sᶜ.card := by linarith

end RestrictionFourier
end Papers.arxiv_2209_03573
end
