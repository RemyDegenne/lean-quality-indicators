public section

namespace Papers.arxiv_2012_12692

open Filter

open scoped Topology

theorem powerExpGCF_convs' (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (powerExpGCF K).convs' n = powerNum K n / powerDen K n ∧
      (powerExpGCF K).convs' n = (powerExpGCF K).convs n := by
  rw [powerExpGCF_def]
  have hp0 : powerNum K 0 = 1 := powerNum_zero K
  rw [← hp0]
  exact ofPaperCoeff_inv_equivTransform_convs' (powerDen_zero K) (powerDen_ne_zero K n)
    (fun k ↦ by
      rw [← powerDet_intCast K k]
      exact powerDet_ne_zero_of_charZero K k)
    (fun j hj ↦ powerCross_ne_zero_of_charZero K hj)
    (by norm_num [powerNum_def, powerDen_def])
    (by norm_num [powerNum_def, powerDen_def])
    (powerExpPartNum_add_three_eq K)
    (by norm_num [powerDen_def])
    (fun k ↦ rfl)

end Papers.arxiv_2012_12692
end
