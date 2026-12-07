@[expose] public section

namespace Papers.arxiv_2410_22548

open Equiv Equiv.Perm Function PaperLib.Equiv.Perm

section CanonicalShuffles

theorem transpositionShuffle_apply_zero {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    transpositionShuffle w 0 = w (w 0) := by simp

end CanonicalShuffles
end Papers.arxiv_2410_22548
end
