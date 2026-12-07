public section

namespace Papers.arxiv_2312_16651

open Finset Function Relation

section HWalksAndKernels

variable {V C : Type*}

@[simp, grind =]
theorem isHKernel_iff {H : Digraph C} {Dc : HColoredDigraph V C} {N : Set V} :
    IsHKernel H Dc N ↔ IsHIndependent H Dc N ∧ IsHAbsorbent H Dc N := by rfl

end HWalksAndKernels
end Papers.arxiv_2312_16651
end
