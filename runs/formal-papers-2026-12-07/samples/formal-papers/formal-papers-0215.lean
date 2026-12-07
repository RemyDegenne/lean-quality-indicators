public section

open Set

open scoped Finset

namespace Papers.arxiv_2604_20016

variable {m : ℕ}

theorem not_isPValueMonotoneCardOnIcc_wapRejectSet :
    ¬ IsPValueMonotoneCardOnIcc (wapRejectSet ex1Weight ex2Alpha) := by
  intro hmono
  rw [isPValueMonotoneCardOnIcc_iff] at hmono
  have hle := hmono ex2PValue_mem_Icc wapNonMonotonePValue_mem_Icc
    ex2PValue_le_wapNonMonotonePValue
  rw [wapRejectSet_ex2, Finset.card_empty] at hle
  have hpos : 0 < #(wapRejectSet ex1Weight ex2Alpha wapNonMonotonePValue) :=
    Finset.card_pos.mpr ⟨1, one_mem_wapRejectSet_wapNonMonotonePValue⟩
  omega

end Papers.arxiv_2604_20016
end
