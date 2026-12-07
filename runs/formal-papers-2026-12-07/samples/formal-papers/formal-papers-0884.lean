public section

namespace Papers.arxiv_2207_05859

open Computability.AutomaticSequence InfiniteWord TauCeti

open PaperLib.Computability PaperLib.Computability.AutomaticSequence

open List (IsPrimitive isPrimitive_iff)

section FirstOrderPredicates

theorem foConj_iff {α : Type*} {w : ℕ → α} {i j n : ℕ} :
    foConj w i j n ↔ IsConjugate (infSlice w i n) (infSlice w j n) := by
  simp only [foConj, foShift_iff, isConjugate_iff_exists_rotate]
  constructor
  · rintro ⟨t, _, _, hrot⟩
    exact ⟨t, hrot.symm⟩
  · rintro ⟨k, hk⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨0, le_rfl, le_rfl, by simp⟩
    · refine ⟨k % n, (Nat.mod_lt k (Nat.pos_of_ne_zero hn0)).le,
        (Nat.mod_lt k (Nat.pos_of_ne_zero hn0)).le, ?_⟩
      set u := infSlice w i n
      have hu : u.length = n := length_infSlice w i n
      have hmod : u.rotate (k % n) = u.rotate k := by
        rw [← hu, List.rotate_mod]
      rw [hmod, hk]

end FirstOrderPredicates
end Papers.arxiv_2207_05859
end
