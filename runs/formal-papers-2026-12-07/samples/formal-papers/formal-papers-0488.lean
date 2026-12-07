public section

namespace Papers.arxiv_2101_05895

section RamseyDecomp

theorem wordSlice_succ_singleton {α : Type*} (u : List α) {i : ℕ} (hi : i < u.length) :
    wordSlice u i (i + 1) = [u[i]'hi] := by
  apply List.ext_getElem
  · rw [wordSlice_length (by omega) hi]; simp
  · intro r hr1 hr2
    have hr0 : r = 0 := Nat.lt_one_iff.mp hr2
    subst hr0
    simp [wordSlice]

end RamseyDecomp
end Papers.arxiv_2101_05895
end
