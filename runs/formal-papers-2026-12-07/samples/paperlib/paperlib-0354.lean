public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

variable {V W : Type*}

section IsDegKIndepSet

theorem isDegKIndepSet_two_iff (G : SimpleGraph V) (S : Set V) :
    IsDegKIndepSet G 2 S ↔ ∀ v ∈ S, (G.neighborSet v ∩ S).encard ≤ 1 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, isDegKIndepSet_succ_iff]
  simp

end IsDegKIndepSet
end PaperLib.SimpleGraph
end
