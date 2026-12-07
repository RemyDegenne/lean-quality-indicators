public section

open Filter Finset

open scoped Topology

namespace DiscreteCalculus

section IteratedDifferences

variable {G : Type*} [AddCommGroup G]

theorem fwdDiff_iterate_pow_eq_factorial {R : Type*} [Ring R] (k : ℕ) :
    fwdDiff^[k] (fun n : ℕ ↦ (n : R) ^ k) = fun _ ↦ (k.factorial : R) := by
  induction k with
  | zero =>
    ext n
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, fwdDiff_natCast_pow, fwdDiff_iterate_finsetSum,
      Finset.sum_range_succ]
    have hlow : ∑ i ∈ Finset.range k,
        fwdDiff^[k] ((k + 1).choose i • fun n : ℕ ↦ (n : R) ^ i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [fwdDiff_iterate_const_smul,
        fwdDiff_iterate_pow_eq_zero_of_lt (Finset.mem_range.1 hi), nsmul_zero]
    rw [hlow, zero_add, fwdDiff_iterate_const_smul, ih]
    ext n
    simp only [Pi.smul_apply, Nat.choose_succ_self_right, Nat.factorial_succ, Nat.cast_mul,
      nsmul_eq_mul]

end IteratedDifferences
end DiscreteCalculus
end
