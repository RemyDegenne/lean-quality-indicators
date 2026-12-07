public section

namespace Papers.arxiv_2504_19196

theorem isMProductSeq_buildSeq_of_dvd {m n r₁ s rₖ : ℕ} {terms : List (ℕ × ℕ)}
    (hm : 2 ≤ m)
    (hpw : (terms.map Prod.fst).Pairwise (· < ·))
    (hterms : ∀ p ∈ terms, 0 < p.1 ∧ p.2 ≤ m - 1)
    (hhead : terms.head? = some (n, r₁)) (hr₁ : 1 ≤ r₁)
    (hlast : terms.getLast? = some (s, rₖ)) (hrₖ : 1 ≤ rₖ)
    (hdvd : ∀ q : ℕ, q.Prime → m ∣ (terms.map fun p ↦ p.2 * p.1.factorization q).sum) :
    IsMProductSeq m (buildSeq terms) ∧
      (buildSeq terms).head? = some n ∧
      (buildSeq terms).getLast? = some s := by
  have hpos : ∀ x ∈ buildSeq terms, 0 < x := by
    intro x hx; obtain ⟨p, hp, _, rfl⟩ := mem_buildSeq_iff.mp hx; exact (hterms p hp).1
  have hpow : ∃ R : ℕ, (buildSeq terms).prod = R ^ m := by
    rw [exists_prod_eq_pow_iff_forall_prime_dvd_sum (by omega) hpos]
    intro q hq; rw [sum_map_factorization_buildSeq]; exact hdvd q hq
  rw [prod_buildSeq] at hpow
  exact isMProductSeq_buildSeq_of_prod_eq_pow hpw (fun p hp ↦ (hterms p hp).2) hhead hr₁ hlast
    hrₖ hpow

end Papers.arxiv_2504_19196
end
