@[expose] public section

namespace Papers.arxiv_2412_02080

open scoped ArithmeticFunction.Omega

theorem wWeight_mul_le {d n : ℕ} (hd : d ≠ 0) (hn : n ≠ 0) :
    wWeight d * wWeight n ≤ wWeight (d * n) := by
  classical
  rw [wWeight_apply_of_ne_zero hd, wWeight_apply_of_ne_zero hn,
    wWeight_apply_of_ne_zero (mul_ne_zero hd hn), Nat.factorization_mul hd hn]
  set S := d.factorization.support ∪ n.factorization.support
  have hd_eq : d.factorization.prod (fun _ k ↦ k.factorial) =
      ∏ p ∈ S, (d.factorization p).factorial := by
    rw [Finsupp.prod]
    exact Finset.prod_subset Finset.subset_union_left fun p _ hp ↦ by
      simp [Finsupp.notMem_support_iff.mp hp]
  have hn_eq : n.factorization.prod (fun _ k ↦ k.factorial) =
      ∏ p ∈ S, (n.factorization p).factorial := by
    rw [Finsupp.prod]
    exact Finset.prod_subset Finset.subset_union_right fun p _ hp ↦ by
      simp [Finsupp.notMem_support_iff.mp hp]
  have hdn_eq : (d.factorization + n.factorization).prod (fun _ k ↦ k.factorial) =
      ∏ p ∈ S, (d.factorization p + n.factorization p).factorial := by
    rw [Finsupp.prod]
    exact Finset.prod_subset Finsupp.support_add fun p _ hp ↦ by
      have hp_add := Finsupp.notMem_support_iff.mp hp
      simp only [Finsupp.add_apply, Nat.add_eq_zero_iff] at hp_add
      simp [hp_add.1, hp_add.2]
  rw [hd_eq, hn_eq, hdn_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun p _ ↦ ?_
  have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (d.factorization p)
    (n.factorization p))
  have hc1 : 1 ≤ (d.factorization p + n.factorization p).choose (d.factorization p) :=
    Nat.choose_pos (Nat.le_add_right _ _)
  rw [Nat.add_sub_cancel_left, mul_assoc] at hc
  calc (d.factorization p).factorial * (n.factorization p).factorial
      ≤ (d.factorization p + n.factorization p).choose (d.factorization p) *
          ((d.factorization p).factorial * (n.factorization p).factorial) :=
        Nat.le_mul_of_pos_left _ hc1
    _ = (d.factorization p + n.factorization p).factorial := hc

end Papers.arxiv_2412_02080
end
