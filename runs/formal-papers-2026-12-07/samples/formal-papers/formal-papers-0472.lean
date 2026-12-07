public section

namespace Papers.arxiv_2207_04379

section DepressedCubicOdd

theorem natCard_depressedCubic_odd {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) :
    Nat.card {x : ℚ_[p] | x ^ 3 + a * x = b} =
      @ite ℕ ((‖a‖ ^ 3 < ‖b‖ ^ 2 ∧ (3 : ℤ) ∣ b.valuation ∧ p % 3 = 1 ∧
            (canonicalDigit b 0 : ZMod p) ^ ((p - 1) / 3) = 1) ∨
         (‖a‖ ^ 3 = ‖b‖ ^ 2 ∧ 0 < ‖cubicUnitDisc a b‖ ∧ ‖cubicUnitDisc a b‖ < 1 ∧
            Even (cubicUnitDisc a b).valuation ∧
            legendreSym p (canonicalDigit (cubicUnitDisc a b) 0 : ℤ) = 1) ∨
         (‖a‖ ^ 3 = ‖b‖ ^ 2 ∧ ‖cubicUnitDisc a b‖ = 1 ∧
            cubicRecurrenceSeq (canonicalDigit a 0 : ZMod p)
              (canonicalDigit b 0 : ZMod p) (p - 2) = 0) ∨
         (‖b‖ ^ 2 < ‖a‖ ^ 3 ∧ Even a.valuation ∧
            legendreSym p (-(canonicalDigit a 0 : ℤ)) = 1)) (Classical.propDecidable _) 3
        (@ite ℕ (‖a‖ ^ 3 = ‖b‖ ^ 2 ∧ cubicUnitDisc a b = 0) (Classical.propDecidable _) 2
          (@ite ℕ ((‖a‖ ^ 3 < ‖b‖ ^ 2 ∧ (3 : ℤ) ∣ b.valuation ∧ p % 3 = 2) ∨
             (‖a‖ ^ 3 = ‖b‖ ^ 2 ∧ 0 < ‖cubicUnitDisc a b‖ ∧ ‖cubicUnitDisc a b‖ < 1 ∧
                (¬ Even (cubicUnitDisc a b).valuation ∨
                  legendreSym p (canonicalDigit (cubicUnitDisc a b) 0 : ℤ) ≠ 1)) ∨
             (‖a‖ ^ 3 = ‖b‖ ^ 2 ∧
                cubicUnitDiscMod a b *
                  (cubicRecurrenceSeq (canonicalDigit a 0 : ZMod p)
                    (canonicalDigit b 0 : ZMod p) (p - 2)) ^ 2 ≠ 0 ∧
                cubicUnitDiscMod a b *
                  (cubicRecurrenceSeq (canonicalDigit a 0 : ZMod p)
                    (canonicalDigit b 0 : ZMod p) (p - 2)) ^ 2 ≠
                  9 * (canonicalDigit a 0 : ZMod p) ^ 2) ∨
             (‖b‖ ^ 2 < ‖a‖ ^ 3 ∧
                (¬ Even a.valuation ∨ legendreSym p (-(canonicalDigit a 0 : ℤ)) ≠ 1)))
            (Classical.propDecidable _) 1 0)) := by
  rcases lt_trichotomy (‖a‖ ^ 3) (‖b‖ ^ 2) with hlt | heq | hgt
  · rw [natCard_depressedCubic_of_norm_cube_lt_sq hp5 ha hb hlt]
    have hne : ¬ ‖a‖ ^ 3 = ‖b‖ ^ 2 := hlt.ne
    have hngt : ¬ ‖b‖ ^ 2 < ‖a‖ ^ 3 := not_lt.mpr hlt.le
    refine ite_eq_of_iff (by simp [hlt, hne, hngt]) rfl ?_
    rw [ite_eq_right_of_eq_false (c := ‖a‖ ^ 3 = ‖b‖ ^ 2 ∧ cubicUnitDisc a b = 0) _ _
      (eq_false fun h ↦ hne h.1)]
    exact ite_eq_of_iff (by simp [hlt, hne, hngt]) rfl rfl
  · rw [natCard_depressedCubic_of_norm_cube_eq_sq hp5 ha hb heq]
    refine ite_eq_of_iff (by simp [heq]) rfl ?_
    refine ite_eq_of_iff (by simp [heq]) rfl ?_
    exact ite_eq_of_iff (by simp [heq]) rfl rfl
  · rw [natCard_depressedCubic_of_norm_sq_lt_cube hp5 ha hb hgt]
    have hne : ¬ ‖a‖ ^ 3 = ‖b‖ ^ 2 := hgt.ne'
    have hnlt : ¬ ‖a‖ ^ 3 < ‖b‖ ^ 2 := not_lt.mpr hgt.le
    by_cases hq : Even a.valuation ∧ legendreSym p (-(canonicalDigit a 0 : ℤ)) = 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hq),
        ite_eq_left_of_eq_true _ _ (eq_true (Or.inr (Or.inr (Or.inr ⟨hgt, hq⟩))))]
    · have hnot3 : ¬ ((‖a‖ ^ 3 < ‖b‖ ^ 2 ∧ (3 : ℤ) ∣ b.valuation ∧ p % 3 = 1 ∧
            (canonicalDigit b 0 : ZMod p) ^ ((p - 1) / 3) = 1) ∨
          (‖a‖ ^ 3 = ‖b‖ ^ 2 ∧ 0 < ‖cubicUnitDisc a b‖ ∧ ‖cubicUnitDisc a b‖ < 1 ∧
            Even (cubicUnitDisc a b).valuation ∧
            legendreSym p (canonicalDigit (cubicUnitDisc a b) 0 : ℤ) = 1) ∨
          (‖a‖ ^ 3 = ‖b‖ ^ 2 ∧ ‖cubicUnitDisc a b‖ = 1 ∧
            cubicRecurrenceSeq (canonicalDigit a 0 : ZMod p)
              (canonicalDigit b 0 : ZMod p) (p - 2) = 0) ∨
          (‖b‖ ^ 2 < ‖a‖ ^ 3 ∧ Even a.valuation ∧
            legendreSym p (-(canonicalDigit a 0 : ℤ)) = 1)) := by
        simp [hnlt, hne, hgt, hq]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hq),
        ite_eq_right_of_eq_false _ _ (eq_false hnot3),
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hne h.1),
        ite_eq_left_of_eq_true _ _ (eq_true (Or.inr (Or.inr (Or.inr ⟨hgt, not_and_or.mp hq⟩))))]

end DepressedCubicOdd
end Papers.arxiv_2207_04379
end
