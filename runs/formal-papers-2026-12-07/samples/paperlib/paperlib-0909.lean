public section

namespace PaperLib.LinearAlgebra.RankHierarchy

universe u v

noncomputable section ColFiniteEndomorphisms

@[simp] theorem endShiftUp_single (K : Type u) [Semiring K] (n : ℕ) (c : K) :
    endShiftUp K (Finsupp.single n c) = Finsupp.single (n + 1) c := by simp [endShiftUp_def]

end ColFiniteEndomorphisms
end PaperLib.LinearAlgebra.RankHierarchy
end
