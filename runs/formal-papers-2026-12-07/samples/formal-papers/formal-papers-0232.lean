public section

namespace Papers.arxiv_2610_12777

open AddMonoidAlgebra

open scoped Matrix

section MainClassification

variable {k : Type*} [Field k] {n : ℕ}

theorem isotropyMatrixSubgroup_eq_bot_of_weightRatRank_eq [CharZero k] {μ : Fin n → k}
    (hr : weightRatRank μ = n) : isotropyMatrixSubgroup μ = ⊥ :=
  eq_bot_iff.mpr fun M hM ↦ Subgroup.mem_bot.mpr <| by
    obtain ⟨b, -, hb⟩ := lem_adapted_basis μ
    obtain ⟨B, C, rfl⟩ := (prop_structure_Gmu μ b hb (adaptedSumEquiv μ) M).mp hM
    have hs0 : n - weightRatRank μ = 0 := by omega
    rw [show B = 0 by ext i; exact Fin.elim0 (finCongr hs0 i),
      show C = 1 from Units.ext (by ext i; exact Fin.elim0 (finCongr hs0 i)),
      adaptedBlockMat_zero_one]

end MainClassification
end Papers.arxiv_2610_12777
end
