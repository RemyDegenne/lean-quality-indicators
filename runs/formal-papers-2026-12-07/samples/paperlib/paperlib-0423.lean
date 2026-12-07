@[expose] public section

open scoped NonUnitalAlgEquiv

namespace Matrix

universe u v w

namespace FinSuppMatrix

theorem exists_nonstabilizing_leftIdeal_chain_nat_int :
    ∃ J : ℕ → NonUnitalSubring (FinSuppMatrix ℕ ℤ),
      Monotone J ∧ (∀ n, (J n).IsLeftIdeal) ∧ ¬ ∃ N, ∀ m ≥ N, J m = J N := by
  let J : ℕ → NonUnitalSubring (FinSuppMatrix ℕ ℤ) := fun n ↦
    { carrier := {A : FinSuppMatrix ℕ ℤ | A.colSupport ⊆ Finset.range n}
      zero_mem' := by simp
      add_mem' := fun {A B} hA hB ↦ (colSupport_add_subset A B).trans (Finset.union_subset hA hB)
      neg_mem' := fun {A} hA ↦ by
        change (-A).colSupport ⊆ Finset.range n; rw [colSupport_neg]; exact hA
      mul_mem' := fun {A B} _ hB ↦ (colSupport_mul_subset A B).trans hB }
  refine ⟨J, fun _ _ hmn _ hA ↦ hA.trans (Finset.range_mono hmn),
    fun _ r A hA ↦ (colSupport_mul_subset r A).trans hA, ?_⟩
  rintro ⟨N, hN⟩
  have hmem : single 0 N (1 : ℤ) ∈ J (N + 1) :=
    (colSupport_single_subset 0 N (1 : ℤ)).trans
      (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (Nat.lt_succ_self N)))
  rw [hN (N + 1) (Nat.le_succ N)] at hmem
  exact (Finset.mem_range.mp (hmem (mem_colSupport_iff.mpr ⟨0, by simp⟩))).false

end FinSuppMatrix
end Matrix
end
