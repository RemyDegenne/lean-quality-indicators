@[expose] public section

open Filter Set Bornology

open scoped NNReal ENNReal Pointwise ZeroAtInfty BoundedContinuousFunction Topology

namespace lp

section L1Compactness

theorem isCompact_closure_one_iff_uniform_tail_subtype {A : Set (lp (fun _ : ℕ ↦ ℝ) 1)}
    (hA : Bornology.IsBounded A) :
    IsCompact (closure A) ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ x ∈ A, ∑' n : {n : ℕ // N + 1 ≤ n}, |(x : ℕ → ℝ) n| < ε := by
  rw [isCompact_closure_one_iff_uniform_tail hA]
  refine forall₂_congr fun ε _ ↦ exists_congr fun N ↦ forall₂_congr fun x _ ↦ ?_
  rw [tsum_subtype_ge_eq_tsum_add (fun n ↦ |(x : ℕ → ℝ) n|) (N + 1)]

end L1Compactness
end lp
end
