@[expose] public section

namespace Papers.arxiv_2606_24840

open TauCeti Young

theorem length_expPool_filter_ge_of_odd (n l : ℕ) (a : List ℕ) {M : ℕ} (hM : ¬ Even M) :
    ((expPool n l a).filter (fun x ↦ decide (M ≤ x))).length =
      2 * ((expPoolPairs n l a).filter (fun p ↦ decide (M ≤ p.1))).length := by
  have h1 := length_filter_lt_add_ge (expPool n l a) M
  have h2 := length_expPool_filter_lt_of_odd n l a hM
  have h3 := length_expPool n l a
  have h4 := length_filter_lt_add_ge ((expPoolPairs n l a).map Prod.fst) M
  have hm1 : (((expPoolPairs n l a).map Prod.fst).filter (fun x ↦ decide (x < M))).length =
      ((expPoolPairs n l a).filter (fun p ↦ decide (p.1 < M))).length := by
    rw [List.filter_map, List.length_map]; rfl
  have hm2 : (((expPoolPairs n l a).map Prod.fst).filter (fun x ↦ decide (M ≤ x))).length =
      ((expPoolPairs n l a).filter (fun p ↦ decide (M ≤ p.1))).length := by
    rw [List.filter_map, List.length_map]; rfl
  rw [hm1, hm2, List.length_map] at h4
  omega

end Papers.arxiv_2606_24840
end
