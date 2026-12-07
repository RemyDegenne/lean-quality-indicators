@[expose] public section

namespace ProbabilityTheory

section Witnesses

theorem exists_nontrivial_eastCoordSegment_witness :
    let y : Fin 2 → ℤ := fun j ↦ if j = 0 then -2 else 1
    (eastCoordSegment y 0).card = 2 ∧ eastCoordSegment y 1 = ∅ ∧
      ∃ x₁ x₂ : ↥(eastCoordSegment y 0),
        eastCoordSegmentParent y 0 x₁ = none ∧ ∃ u, eastCoordSegmentParent y 0 x₂ = some u := by
  intro y
  let x₁ : Fin 2 → ℤ := fun j ↦ if j = 0 then -1 else 1
  let x₂ : Fin 2 → ℤ := fun j ↦ if j = 0 then 0 else 1
  have hx1 : x₁ ∈ eastCoordSegment y 0 := mem_eastCoordSegment_iff.mpr
    ⟨by simp [x₁, y], by simp [x₁], fun j hj ↦ by fin_cases j <;> simp_all [x₁, y]⟩
  have hx2 : x₂ ∈ eastCoordSegment y 0 := mem_eastCoordSegment_iff.mpr
    ⟨by simp [x₂, y], by simp [x₂], fun j hj ↦ by fin_cases j <;> simp_all [x₂, y]⟩
  refine ⟨by rw [card_eastCoordSegment (by simp [y])]; rfl,
    eastCoordSegment_eq_empty_of_nonneg (by simp [y]), ⟨x₁, hx1⟩, ⟨x₂, hx2⟩, ?_, ?_⟩
  · rw [eastCoordSegmentParent_none_iff]; ext j; fin_cases j <;> simp [x₁, y]
  · refine Option.ne_none_iff_exists'.mp fun h ↦ ?_
    have h0 := congrFun ((eastCoordSegmentParent_none_iff y 0 ⟨x₂, hx2⟩).mp h) 0
    simp [x₂, y] at h0

end Witnesses
end ProbabilityTheory
end
