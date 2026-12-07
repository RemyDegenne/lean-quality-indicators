public section

namespace Papers.arxiv_2412_21118

scoped instance instFintypePauliSymbol : Fintype PauliSymbol :=
  Fintype.ofEquiv (Fin 4) pauliSymbolEquivFin4.symm

theorem quatMax_le_one {q : QuatBelief} (hq : IsQuatProbDist q) :
    quatMax q ≤ 1 := by
  rw [quatMax_def]
  exact max_le (max_le (hq.apply_le_one .I) (hq.apply_le_one .X))
    (max_le (hq.apply_le_one .Y) (hq.apply_le_one .Z))

end Papers.arxiv_2412_21118
end
