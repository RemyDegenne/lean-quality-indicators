public section

namespace Papers.arxiv_2512_12335

open InformationTheory.Coding InformationTheory.Coding.FineRingECode

open scoped Matrix

section Table8a

theorem tab8a_7_lit_refuted : tab8a_7LitCode.IsFree ∧ tab8a_7LitCode.codeRank = 7 ∧
    hullRank tab8a_7LitCode = 0 ∧
    (tab8a_7LitCode : Set (Fin 7 → FineRingE)).hammingMinDist = 1 ∧
    ¬ IsOptimalHullCode tab8a_7LitCode 1 := by
  have hli : LinearIndependent (ZMod 2) tab8a_7LitG.row :=
    linearIndependent_of_bitmasks tab8a_7LitG [65, 66, 68, 72, 80, 96, 64]
      (by decide) (by decide)
  obtain ⟨hf, hr, hh, hd⟩ := codeParams_of_bitmasks (l := 0) (d := 1) tab8a_7LitG
    [65, 66, 68, 72, 80, 96, 64] hli (by decide) (by decide) (by decide)
  exact ⟨hf, hr, hh, hd, fun hopt ↦ absurd (hh.symm.trans hopt.hullRank_eq) (by decide)⟩

end Table8a
end Papers.arxiv_2512_12335
end
