public section

namespace Papers.arxiv_2211_15514

open Set

open scoped BigOperators

@[simp] theorem nodeAffinityDiag_of_none_some {V : Type*} (lam e M nodeDMax : ℝ)
    (F₀ F₁ : V → Option PlanarPoint) {a j : V} {y : PlanarPoint}
    (ha : F₀ a = none) (hj : F₁ j = some y) :
    nodeAffinityDiag lam e M nodeDMax F₀ F₁ a j = (1 - lam) * (1 - e * M / nodeDMax) := by
  simp [nodeAffinityDiag, ha, hj]

end Papers.arxiv_2211_15514
end
