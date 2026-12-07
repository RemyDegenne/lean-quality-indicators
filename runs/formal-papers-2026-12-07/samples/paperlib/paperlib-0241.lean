public section

open scoped BigOperators

namespace YoungDiagram

@[grind =]
theorem isStrictPartition_ofPartition_iff {n : ℕ} {p : n.Partition} :
    (ofPartition p).IsStrictPartition ↔ p ∈ Nat.Partition.distincts n := by
  rw [← nodup_rowLens_iff_isStrictPartition, rowLens_ofPartition_eq_sort_parts,
    ← Multiset.coe_nodup, Multiset.sort_eq, Nat.Partition.distincts, Finset.mem_filter]
  simp

end YoungDiagram
end
