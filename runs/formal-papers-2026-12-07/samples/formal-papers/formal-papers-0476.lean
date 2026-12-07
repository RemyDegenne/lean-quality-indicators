@[expose] public section

noncomputable section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2205_04774

section ResourceCounts

lemma miyamotoShinagawaRawPSSCount_def (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] :
    miyamotoShinagawaRawPSSCount V =
      genPileScrambleClassCount (fun v : V ↦ inDegree v + outDegree v + 1) + 1 := rfl

end ResourceCounts
end Papers.arxiv_2205_04774
end
end
