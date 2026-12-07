public section

namespace Papers.arxiv_2606_23645

open Complex MeasureTheory Set

section HalfLatticeAndMetricGraph2D

@[simp] lemma supportFilterMetricGraph2D_src (S : Set (ℤ × ℤ)) (ℓ_mat : S → ℝ)
    (hℓ_mat : ∀ pq : S, 0 < ℓ_mat pq) (e : (ℤ × ℤ) × S) :
    (supportFilterMetricGraph2D S ℓ_mat hℓ_mat).src e = e.1 := by rfl

end HalfLatticeAndMetricGraph2D
end Papers.arxiv_2606_23645
end
