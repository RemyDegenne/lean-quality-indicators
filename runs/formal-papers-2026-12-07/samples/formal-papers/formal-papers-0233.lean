public section

namespace Papers.arxiv_2304_14141

open scoped BigOperators ComplexConjugate Polynomial

section Theorem22Part1

theorem not_linearIndependent_rat_cyclotomicLogVal1_of_not_isPrimePow {q : ℕ} (hq : 3 ≤ q)
    (hodd : Odd q) (hnp : ¬ IsPrimePow q) :
    ¬ LinearIndependent ℚ (fun a : cyclotomicLogIndices1 q ↦ cyclotomicLogVal q a.1) := by
  intro hli
  have hc_sum : ∑ a : cyclotomicLogIndices1 q, (1 : ℚ) • cyclotomicLogVal q a.1 = 0 := by
    simpa using sum_cyclotomicLogVal_eq_zero_of_not_isPrimePow hq hodd hnp
  exact one_ne_zero
    (Fintype.linearIndependent_iff.mp hli (fun _ ↦ 1) hc_sum ⟨1, one_mem_cyclotomicLogIndices1 hq⟩)

end Theorem22Part1
end Papers.arxiv_2304_14141
end
