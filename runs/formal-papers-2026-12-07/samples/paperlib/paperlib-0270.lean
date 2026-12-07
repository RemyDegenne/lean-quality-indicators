public section

namespace PaperLib.TenseLogic

universe u v w w₁ w₂

@[simp] theorem seqLabels_map {L₁ : Type w₁} {L₂ : Type w₂} {V : Type u}
    [DecidableEq L₁] [DecidableEq L₂] (f : L₁ → L₂)
    (R : List (TenseRelAtom L₁)) (Γ : List (LabelledTenseFormula L₁ V)) :
    seqLabels (R.map (TenseRelAtom.map f)) (Γ.map (LabelledTenseFormula.map f)) =
      (seqLabels R Γ).image f := by
  ext z
  simp only [mem_seqLabels_iff, List.mem_map, Finset.mem_image]
  constructor
  · rintro (⟨_, ⟨a, ha, rfl⟩, h⟩ | ⟨_, ⟨φ, hφ, rfl⟩, h⟩)
    · rcases h with rfl | rfl
      · exact ⟨a.src, Or.inl ⟨a, ha, Or.inl rfl⟩, rfl⟩
      · exact ⟨a.dst, Or.inl ⟨a, ha, Or.inr rfl⟩, rfl⟩
    · exact ⟨φ.label, Or.inr ⟨φ, hφ, rfl⟩, h⟩
  · rintro ⟨x, hx, rfl⟩
    rcases hx with ⟨a, ha, rfl | rfl⟩ | ⟨φ, hφ, rfl⟩
    · exact Or.inl ⟨a.map f, ⟨a, ha, rfl⟩, Or.inl rfl⟩
    · exact Or.inl ⟨a.map f, ⟨a, ha, rfl⟩, Or.inr rfl⟩
    · exact Or.inr ⟨φ.map f, ⟨φ, hφ, rfl⟩, rfl⟩

end PaperLib.TenseLogic
end
