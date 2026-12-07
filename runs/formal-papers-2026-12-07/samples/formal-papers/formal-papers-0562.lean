namespace Papers.arxiv_2601_18232

public section

open scoped BigOperators Matrix ComplexConjugate

lemma permanent_eq_sum_row {n : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin n) (Fin n) R) :
    M.permanent = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M i (σ i) := by
  change ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M (σ i) i =
    ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M i (σ i)
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
  refine Fintype.prod_equiv σ _ _ fun i => ?_
  simp

end
end Papers.arxiv_2601_18232
