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

scoped instance instDecidableRelBiadjGraph {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    DecidableRel (biadjGraph A).Adj := fun u v ↦
  match u, v with
  | Sum.inl i, Sum.inr j => decidable_of_iff' _ (biadjGraph_adj_inl_inr A i j)
  | Sum.inr j, Sum.inl i => decidable_of_iff' _ (biadjGraph_adj_inr_inl A j i)
  | Sum.inl i₁, Sum.inl i₂ => isFalse (biadjGraph_adj_inl_inl A i₁ i₂)
  | Sum.inr j₁, Sum.inr j₂ => isFalse (biadjGraph_adj_inr_inr A j₁ j₂)

lemma packingNumber_nonempty (a b m : ℕ) :
    { k : ℕ | ∃ C : Multiset (Finset (Fin m)), IsPacking a b m C ∧ C.card = k }.Nonempty :=
  ⟨0, 0, isPacking_zero a b m, rfl⟩

end Papers.arxiv_2203_02283
end
