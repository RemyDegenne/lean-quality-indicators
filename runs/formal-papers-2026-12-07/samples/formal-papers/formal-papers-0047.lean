public section

namespace Papers.arxiv_2603_25307

theorem zeckendorfSupport_sum_fib {S : Finset ℕ} (hS : IsZeckendorfSupport S) :
    zeckendorfSupport (∑ e ∈ S, Nat.fib e) = S := by
  let l := S.sort (· ≥ ·)
  have hrep : l.IsZeckendorfRep := sort_ge_isZeckendorfRep_of_isZeckendorfSupport hS
  have hsum : (l.map Nat.fib).sum = ∑ e ∈ S, Nat.fib e := by
    have hnodup : l.Nodup := Finset.sort_nodup S (· ≥ ·)
    rw [← List.sum_toFinset _ hnodup]
    congr 1
    ext x
    simp [l]
  rw [zeckendorfSupport, ← hsum, Nat.zeckendorf_sum_fib hrep]
  ext x
  simp [l]

end Papers.arxiv_2603_25307
end
