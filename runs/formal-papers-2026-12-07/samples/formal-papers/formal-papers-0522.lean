public section

noncomputable section

namespace Papers.arxiv_2405_06190

open Matrix

open scoped ComplexConjugate ContinuousMap InnerProductSpace Matrix.Norms.Frobenius

open scoped RealInnerProductSpace Topology unitInterval

section RealDeformationRetract

theorem realUnitNormalMatrices_strongDeformationRetract (d : ℕ) :
    ∃ r : C(↥(realNonNilpotentMatrices d), ↥(realUnitNormalMatrices d)),
      (∀ x,
        r (ContinuousMap.inclusion realUnitNormalMatrices_subset_realNonNilpotentMatrices x) =
          x) ∧
      Nonempty
        (((ContinuousMap.inclusion realUnitNormalMatrices_subset_realNonNilpotentMatrices).comp
          r).HomotopyRel (.id _) {x | x.1 ∈ realUnitNormalMatrices d}) := by
  obtain ⟨r₁, hr₁, ⟨H₁⟩⟩ := realNormalNonzero_strongDeformationRetract_realNonNilpotent d
  obtain ⟨r₂, hr₂, ⟨H₂⟩⟩ := realUnitNormal_strongDeformationRetract_realNormalNonzero d
  let i := ContinuousMap.inclusion (realNormalNonzero_subset_realNonNilpotentMatrices (d := d))
  let j := ContinuousMap.inclusion (realUnitNormalMatrices_subset_realNormalNonzero (d := d))
  have hij : i.comp j =
      ContinuousMap.inclusion (realUnitNormalMatrices_subset_realNonNilpotentMatrices (d := d)) :=
    ContinuousMap.ext fun _ ↦ rfl
  have hrange₁ :
      Set.range i = {x : ↥(realNonNilpotentMatrices d) | x.1 ∈ realNormalMatrices d \ {0}} :=
    Set.range_inclusion (realNormalNonzero_subset_realNonNilpotentMatrices (d := d))
  have hrange₂ :
      Set.range j = {x : ↥(realNormalMatrices d \ {0}) | x.1 ∈ realUnitNormalMatrices d} :=
    Set.range_inclusion (realUnitNormalMatrices_subset_realNormalNonzero (d := d))
  have hrange : Set.range (i.comp j) =
      {x : ↥(realNonNilpotentMatrices d) | x.1 ∈ realUnitNormalMatrices d} := by
    rw [hij]
    exact Set.range_inclusion (realUnitNormalMatrices_subset_realNonNilpotentMatrices (d := d))
  have hH₁ : (ContinuousMap.id _).HomotopicRel (i.comp r₁) (Set.range i) := by
    rw [hrange₁]
    exact ⟨H₁.symm⟩
  have hH₂ : (ContinuousMap.id _).HomotopicRel (j.comp r₂) (Set.range j) := by
    rw [hrange₂]
    exact ⟨H₂.symm⟩
  obtain ⟨H⟩ := ContinuousMap.HomotopicRel.comp_retractions hH₁ hH₂ hr₁
  rw [hrange, hij] at H
  refine ⟨r₂.comp r₁, fun x ↦ ?_, ⟨H.symm⟩⟩
  change r₂ (r₁ (i (j x))) = x
  rw [hr₁ (j x), hr₂ x]

end RealDeformationRetract
end Papers.arxiv_2405_06190
end
end
