namespace Papers.arxiv_2309_01250

open Cslib.Quantum

public section

theorem wireSet_maxCircuit_subset {m q : ℕ} (u v out : Fin q ↪ Fin m)
    (carry : Fin (q + 1) ↪ Fin m) (muxAnc : Fin q ↪ Fin m)
    (huv : Disjoint (Finset.univ.image u) (Finset.univ.image v))
    (huo : Disjoint (Finset.univ.image u) (Finset.univ.image out))
    (huc : Disjoint (Finset.univ.image u) (Finset.univ.image carry))
    (hua : Disjoint (Finset.univ.image u) (Finset.univ.image muxAnc))
    (hvo : Disjoint (Finset.univ.image v) (Finset.univ.image out))
    (hvc : Disjoint (Finset.univ.image v) (Finset.univ.image carry))
    (hva : Disjoint (Finset.univ.image v) (Finset.univ.image muxAnc))
    (hoc : Disjoint (Finset.univ.image out) (Finset.univ.image carry))
    (hoa : Disjoint (Finset.univ.image out) (Finset.univ.image muxAnc))
    (hca : Disjoint (Finset.univ.image carry) (Finset.univ.image muxAnc)) :
    (maxCircuit u v out carry muxAnc huv huo huc hua hvo hvc hva hoc hoa hca).wireSet ⊆
      Finset.univ.image u ∪ Finset.univ.image v ∪ Finset.univ.image out ∪
        Finset.univ.image carry ∪ Finset.univ.image muxAnc := by
  intro j hj
  simp only [maxCircuit, LayeredCircuit.wireSet_seq, Finset.mem_union] at hj
  rcases hj with h1 | h2
  · have hm := wireSet_leCircuit_subset u v carry huv huc hvc h1
    simp only [Finset.mem_union] at hm ⊢
    rcases hm with (h | h) | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inr h)
  · have hm := wireSet_muxCircuit_subset (carry ⟨q, Nat.lt_succ_self q⟩) v u out muxAnc
      _ _ _ _ huv.symm hvo hva huo hua hoa h2
    simp only [Finset.mem_insert, Finset.mem_union] at hm ⊢
    rcases hm with rfl | (((h | h) | h) | h)
    · exact Or.inl (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inr h

end
end Papers.arxiv_2309_01250
