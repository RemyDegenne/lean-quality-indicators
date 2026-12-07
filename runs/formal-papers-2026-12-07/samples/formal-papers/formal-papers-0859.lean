public section

noncomputable section

open scoped BigOperators Topology ContDiff

open Complex Finset

namespace Papers.arxiv_2504_05850

theorem spinBox_fin1_eq_spin1BoxApply (lam : ℂ) (F : PairPartition2 (Fin 1) → ℂ → ℂ) (z : ℂ) :
    let app := spin1BoxApply lam (F spin1Part1) (F spin1Part2)
    spinBox lam F spin1Part1 z = app.1 z ∧ spinBox lam F spin1Part2 z = app.2 z := by
  have hdisj : ({spin1Part1, spin1Part2} : Finset (PairPartition2 (Fin 1))) = Finset.univ := by
    ext ρ; simp [fin1_partition_cases ρ]
  have hz1_p1 : z1ContractZ2Deriv F spin1Part1 = F spin1Part2 := by
    ext w; rw [z1ContractZ2Deriv_def, ← hdisj, Finset.sum_pair spin1Part_ne]
    have h0 : (Finset.univ.filter fun x : Fin 1 ↦
        ∃ hx : spin1Part1.slot x = some 1, slot1ToSlot0 spin1Part1 x hx = spin1Part1) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x _ ⟨hx, _⟩ ↦ by simp [spin1Part1] at hx
    rw [h0, spin1_z1_p2]; simp
  have hz1_p2 : z1ContractZ2Deriv F spin1Part2 = fun _ ↦ 0 := by
    ext w; rw [z1ContractZ2Deriv_def]; refine Finset.sum_eq_zero fun ρ _ ↦ ?_
    have h0 : (Finset.univ.filter fun x : Fin 1 ↦
        ∃ hx : ρ.slot x = some 1, slot1ToSlot0 ρ x hx = spin1Part2) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x _ ⟨hx, htr⟩ ↦ by
        have hs0 := slot1ToSlot0_slot_self ρ x hx; rw [htr] at hs0; simp [spin1Part2] at hs0
    rw [h0]; simp
  rw [spin1BoxApply_def]; constructor
  · rw [spinBox_def, spinBoxDiag_def, spinBoxNilp_def, spin1Part_counts.1, hz1_p1,
      z2Laplacian_fin1_eq_zero]
    simp
  · rw [spinBox_def, spinBoxDiag_def, spinBoxNilp_def, spin1Part_counts.2, hz1_p2, deltaOp_const,
      z2Laplacian_fin1_eq_zero]
    simp

end Papers.arxiv_2504_05850
end
end
