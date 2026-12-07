@[expose] public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2507_02539

open Finset

section FrobeniusYoungWedderburn

theorem sum_sq_standardCount_three :
    (∑ μ : Nat.Partition 3, TauCeti.standardCount (YoungDiagram.ofPartition μ) ^ 2) =
      TauCeti.standardCount (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 3)) ^ 2 +
        TauCeti.standardCount
          (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)) ^ 2 +
        TauCeti.standardCount (YoungDiagram.ofPartition (Nat.Partition.indiscrete 3)) ^ 2 := by
  have hne := TauCeti.partition_three_pairwise_ne
  let s : Finset (Nat.Partition 3) :=
    {TauCeti.Nat.Partition.ones 3, TauCeti.Nat.Partition.singletonSecondRow 1,
      Nat.Partition.indiscrete 3}
  have huniv : s = Finset.univ := Finset.eq_univ_iff_forall.mpr fun μ ↦ by
    rcases Nat.Partition.eq_three_cases μ with rfl | rfl | rfl <;> simp [s]
  rw [← huniv, Finset.sum_insert (by simp [hne.2.1.symm, hne.2.2.symm]),
    Finset.sum_insert (by simp [hne.1.symm]), Finset.sum_singleton, add_assoc]

end FrobeniusYoungWedderburn
end Papers.arxiv_2507_02539
end
