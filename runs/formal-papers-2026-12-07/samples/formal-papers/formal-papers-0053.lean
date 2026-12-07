@[expose] public section

namespace Papers.arxiv_2103_16723

open AddSubmonoid

section FixedFrobeniusSetsAndSpecialGaps

theorem lemma_twentyseven_counterexample :
    let S := AddSubmonoid.closure ({6, 8, 9, 10, 11, 13} : Set ℕ)
    S.IsNumericalSemigroup ∧ numericalConcentration S = 2 ∧ 3 ∈ S.specialGaps ∧
      (3 : ℤ) ≠ S.numericalFrobenius ∧ (S.insertSpecialGap 3).IsNumericalSemigroup ∧
      numericalConcentration (S.insertSpecialGap 3) = 3 ∧
      numericalConcentration (S.insertSpecialGap 3) ≠ 2 := by
  intro S
  have hS_mem : ∀ n, n ∈ S ↔ n ∈ ({0, 6} : Finset ℕ) ∨ 8 ≤ n := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      mem_closure_finset_iff {6, 8, 9, 10, 11, 13} {0, 6} 6 8
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨⟨hS, hconc, hF⟩, _⟩ := mem_concTwoFixedFrob_of_finset {0, 6} 8 7 6 hS_mem
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3_sg : 3 ∈ S.specialGaps := by
    rw [mem_specialGaps_iff_add hS]
    refine ⟨fun h3 ↦ by rw [hS_mem] at h3; simp at h3, (hS_mem 6).mpr (by decide),
      fun s hs hspos ↦ ?_⟩
    rw [hS_mem] at hs ⊢; simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢; omega
  let T := S.insertSpecialGap 3
  have hT_ns : T.IsNumericalSemigroup := isNumericalSemigroup_insertSpecialGap hS 3
  have hT_mem : ∀ n, n ∈ T ↔ n = 0 ∨ n = 3 ∨ n = 6 ∨ 8 ≤ n := fun n ↦ by
    rw [mem_insertSpecialGap_iff h3_sg, hS_mem]; simp; omega
  have hconcT_le : numericalConcentration T ≤ 3 :=
    (numericalConcentration_le_iff hT_ns).mpr fun s hs hs0 ↦ by
      rcases (hT_mem s).mp hs with rfl | rfl | rfl | hs8
      · exact absurd rfl hs0
      · have hle := nextIn_le ((hT_mem 6).mpr (by omega)) (by decide : 3 < 6); omega
      · have hle := nextIn_le ((hT_mem 8).mpr (by omega)) (by decide : 6 < 8); omega
      · have hle := nextIn_le ((hT_mem (s + 1)).mpr (by omega)) (by omega : s < s + 1); omega
  have hconcT_ge : 3 ≤ numericalConcentration T := by
    have hnext3 : 6 ≤ nextIn T 3 := by
      by_contra! hlt
      have hmem := nextIn_mem hT_ns 3; have hgt := lt_nextIn hT_ns 3; rw [hT_mem] at hmem; omega
    exact le_trans (by omega) (sub_le_numericalConcentration hT_ns ((hT_mem 3).mpr (by omega))
      (by decide))
  have hconcT : numericalConcentration (S.insertSpecialGap 3) = 3 := le_antisymm hconcT_le hconcT_ge
  exact ⟨hS, hconc, h3_sg, by rw [hF]; decide, hT_ns, hconcT, by rw [hconcT]; decide⟩

end FixedFrobeniusSetsAndSpecialGaps
end Papers.arxiv_2103_16723
end
