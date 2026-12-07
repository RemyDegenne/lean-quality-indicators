public section

open Finset Matrix

namespace Papers.arxiv_2203_02283

scoped instance instDecidableHasAllOneMinor {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (a b : ℕ) :
    Decidable (HasAllOneMinor A a b) :=
  @decidable_of_iff' _ _ (hasAllOneMinor_iff_powersetCard A a b) <|
    Finset.decidableExistsAndFinset (p := fun R ↦
      ∃ C ∈ (Finset.univ : Finset (Fin n)).powersetCard b, ∀ i ∈ R, ∀ j ∈ C, A i j = true)
      (_hp := fun R ↦ Finset.decidableExistsAndFinset (p := fun C ↦
        ∀ i ∈ R, ∀ j ∈ C, A i j = true)
        (_hp := fun _ ↦ @Finset.decidableDforallFinset _ _ _
          (fun _ _ ↦ @Finset.decidableDforallFinset _ _ _ (fun _ _ ↦ inferInstance))))

scoped instance instDecidableIsAdmissible {m n : ℕ} (a b : ℕ) (A : Matrix (Fin m) (Fin n) Bool) :
    Decidable (IsAdmissible a b A) :=
  decidable_of_iff' (¬ HasAllOneMinor A a b) (by rw [isAdmissible_def])

lemma zarankiewiczMatrix_symm (a b m n : ℕ) :
    zarankiewiczMatrix a b m n = zarankiewiczMatrix b a n m := by
  apply le_antisymm
  · rw [zarankiewiczMatrix_le_iff]
    intro A hA
    rw [← onesCount_transpose]
    exact onesCount_le_zarankiewiczMatrix ((isAdmissible_transpose_iff A a b).mpr hA)
  · rw [zarankiewiczMatrix_le_iff]
    intro A hA
    rw [← onesCount_transpose]
    exact onesCount_le_zarankiewiczMatrix ((isAdmissible_transpose_iff A b a).mpr hA)

end Papers.arxiv_2203_02283
end
