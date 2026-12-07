public section

noncomputable section

open Filter Set Topology

namespace PaperLib.Optimization.Minimax

section MinimaxBasic

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

lemma le_innerSupVal {Γ : Set E} {Ξ : Set F} [CompactSpace ↥Ξ]
    (φ : C(↥Γ × ↥Ξ, ℝ)) (γ : ↥Γ) (ξ : ↥Ξ) :
    φ (γ, ξ) ≤ innerSupVal Γ Ξ φ γ :=
  le_ciSup (bddAbove_inner_range φ γ) ξ

end MinimaxBasic
end PaperLib.Optimization.Minimax
end
end
