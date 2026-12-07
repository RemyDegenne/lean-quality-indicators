public section

namespace Papers.arxiv_2204_07425

open Matrix

section GeneralMatrixBridge

variable {U V : Type*}

theorem card_nonadjColFinset_eq [Fintype V] {G : SimpleGraph (U ⊕ V)} {A : Matrix U V ℝ}
    (hA : ∀ u v, 0 ≤ A u v) (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v))
    (X : Finset U) : (nonadjColFinset A X).card = Fintype.card V - (bipartiteBiUnion G X).card := by
  classical
  have hsum := sum_neighborColFinset_add_sum_nonadjColFinset A X (fun _ : V ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at hsum
  rw [neighborColFinset_eq_bipartiteBiUnion hA hsupp] at hsum; omega

end GeneralMatrixBridge
end Papers.arxiv_2204_07425
end
