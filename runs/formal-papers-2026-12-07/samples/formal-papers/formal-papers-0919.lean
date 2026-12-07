public section

noncomputable section

namespace Papers.arxiv_2510_13612

open scoped MonomialOrder

section Example15FrobeniusTree

theorem ex15_level6_eq_empty :
    frobeniusLevel exCone53 ex12P MonomialOrder.degLex ex15Frob 6 = ∅ := by
  have hok5 : ∀ ls ∈ ex15Level5Ls, isEx15ValidSmall ls = true := by
    intro ls hls
    exact List.all_eq_true.mp (by decide : ex15Level5Ls.all isEx15ValidSmall = true) ls hls
  have hflat : ex15Level5Ls.flatMap (fun l ↦ (ex15FrobChildrenPairs l).map fun x ↦ x :: l) =
      [] := by
    decide
  rw [frobeniusLevel_succ, ex15_level5_eq, ex15Frob_def,
    ex15_levels_step ex15Level5Ls [] hok5 hflat]
  ext S
  simp

end Example15FrobeniusTree
end Papers.arxiv_2510_13612
end
end
