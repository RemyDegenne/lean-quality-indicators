public section

open PaperLib.Polynomial

noncomputable section

open scoped Nat Polynomial PowerSeries

namespace PaperLib.Polynomial

open _root_.Polynomial

section Defs

variable {K : Type*} [CommRing K]

theorem IsShefferSequence.isDeltaSeries {g f : K⟦X⟧} {S : ℕ → K[X]}
    (hS : IsShefferSequence g f S) : PaperLib.PowerSeries.IsDeltaSeries f := by
  have h00 := hS.2 0 0; rw [umbralPair_const_seq_zero hS 0] at h00
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, ite_true] at h00
  have h01 := hS.2 0 1; rw [umbralPair_const_seq_zero hS 1] at h01
  simp only [pow_one, Nat.factorial_zero, Nat.cast_one, zero_ne_one, ite_false, mul_zero,
    map_mul, ← mul_assoc, h00, one_mul] at h01
  have hS1_coeff : ∀ j, 2 ≤ j → (S 1).coeff j = 0 := fun j hj ↦
    coeff_eq_zero_of_degree_lt ((hS.1 1).trans_lt (WithBot.coe_lt_coe.mpr hj))
  have hS1 : S 1 = (S 1).coeff 0 • (X ^ 0 : K[X]) + (S 1).coeff 1 • (X ^ 1 : K[X]) := by
    ext j; rcases j with _ | _ | j <;> simp [coeff_one, coeff_X, hS1_coeff]
  have h11 := hS.2 1 1
  rw [hS1, pow_one, PaperLib.PowerSeries.umbralPair_add_right,
    PaperLib.PowerSeries.umbralPair_smul_right, PaperLib.PowerSeries.umbralPair_smul_right,
    PaperLib.PowerSeries.umbralPair_X_pow_right, PaperLib.PowerSeries.umbralPair_X_pow_right,
    _root_.PowerSeries.coeff_zero_eq_constantCoeff, map_mul, h01, mul_zero,
    _root_.PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ _root_.PowerSeries.coeff i g * _root_.PowerSeries.coeff j f),
    Finset.sum_range_succ, Finset.sum_range_one] at h11
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul, ite_true, mul_zero,
    zero_add, Nat.sub_self, Nat.sub_zero, _root_.PowerSeries.coeff_zero_eq_constantCoeff, h01,
    add_zero] at h11
  rw [PaperLib.PowerSeries.isDeltaSeries_iff]
  refine ⟨h01, IsUnit.of_mul_eq_one ((S 1).coeff 1 * _root_.PowerSeries.constantCoeff g) ?_⟩
  linear_combination h11

end Defs
end PaperLib.Polynomial
end
end
