@[expose] public section

namespace BooleanFunction

open scoped BigOperators BooleanFunction

open CommunicationComplexity (boolSign_false boolSign_true boolSign_not
  boolSign_eq_one_or_neg_one)

noncomputable section

section InfluencesAndSharpness

theorem tribesFun_kkl_sharpness {w : ℕ} (hw : 1 ≤ w) :
    Fintype.card (TribesIdx w) = w * 2 ^ w ∧
      2 ≤ Fintype.card (TribesIdx w) ∧
      IsBoolValued (tribesFun w) ∧
      cubeExpect (fun x : TribesIdx w → Bool ↦ if tribesFun w x = 1 then (1 : ℝ) else 0) =
        (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w) ∧
      ((1 : ℝ) / 4 ≤ (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w) ∧
        (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w) ≤ 1 / 2) ∧
      (3 : ℝ) / 4 ≤ cubeVar (tribesFun w) ∧
      ∀ rc : TribesIdx w,
        coordInf rc (tribesFun w) =
            (2 : ℝ) ^ (1 - (w : ℤ)) * (1 - (2 : ℝ)⁻¹ ^ w) ^ (2 ^ w - 1) ∧
          coordInf rc (tribesFun w) ≤ 2 * (w : ℝ) / (Fintype.card (TribesIdx w) : ℝ) ∧
          2 * (w : ℝ) / (Fintype.card (TribesIdx w) : ℝ) ≤
            (2 / Real.log 2) *
              (Real.log (Fintype.card (TribesIdx w) : ℝ) /
                (Fintype.card (TribesIdx w) : ℝ)) :=
  ⟨card_tribesIdx w, two_le_card_tribesIdx hw, isBoolValued_tribesFun w,
    cubeExpect_tribesBool_false w, ⟨one_fourth_le_prob_tribesFun hw, prob_tribesFun_le_one_half hw⟩,
    three_fourths_le_cubeVar_tribesFun hw, fun rc ↦
      ⟨coordInf_tribesFun hw rc, coordInf_tribesFun_le_two_mul_div_card hw rc,
        two_mul_div_card_tribesIdx_le_log_div_card hw⟩⟩

end InfluencesAndSharpness
end
end BooleanFunction
end
