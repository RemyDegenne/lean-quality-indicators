public section

namespace Papers.arxiv_1710_02229

section BaireSpaces

theorem baireSpace_iff_forall_isOpen_nonempty_isSecondCategory {X : Type*} [TopologicalSpace X] :
    BaireSpace X ↔ ∀ U : Set X, IsOpen U → U.Nonempty → IsSecondCategory U := by
  simpa only [isSecondCategory_iff] using
    (baireSpace_iff_forall_isOpen_nonempty_not_isMeagre (X := X))

end BaireSpaces
end Papers.arxiv_1710_02229
end
