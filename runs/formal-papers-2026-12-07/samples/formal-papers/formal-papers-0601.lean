@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2608_07910

namespace ReturnPath

@[simp, grind =]
theorem states_last (γ : ReturnPath) : γ.states (Fin.last γ.steps) = baseState.1 := by
  simp [states]

end ReturnPath
end Papers.arxiv_2608_07910
end
