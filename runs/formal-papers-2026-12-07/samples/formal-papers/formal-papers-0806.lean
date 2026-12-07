@[expose] public section

namespace Papers.arxiv_2407_03574

open Function

section ShiftedGrid

theorem hasInternallyConnectedProperty_shiftGridCell (d : ℕ) :
    HasInternallyConnectedProperty (Set.range (shiftGridCell d)) := by
  induction d with
  | zero =>
      rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ _; rw [Subsingleton.elim k k']
      exact areNeighbors_self_of_isConnected_interior
        (isConnected_interior_shiftGridCell 0 k') (shiftGridCell_subset_closure_interior 0 k')
  | succ d ih =>
      rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ hconn
      rcases nonempty_closure_inter_of_isConnected_union
          (isConnected_shiftGridCell (d + 1) k).nonempty
          (isConnected_shiftGridCell (d + 1) k').nonempty hconn with ⟨z, hzk, hzk'⟩
      rw [closure_shiftGridCell] at hzk hzk'
      have hlast_k := hzk (Fin.last d); have hlast_k' := hzk' (Fin.last d)
      simp only [shiftGridOrigin_succ_last] at hlast_k hlast_k'
      have hle₁ : k (Fin.last d) ≤ k' (Fin.last d) + 1 := by
        exact_mod_cast hlast_k.1.trans hlast_k'.2
      have hle₂ : k' (Fin.last d) ≤ k (Fin.last d) + 1 := by
        exact_mod_cast hlast_k'.1.trans hlast_k.2
      rcases (by omega : k (Fin.last d) = k' (Fin.last d) ∨ k' (Fin.last d) = k (Fin.last d) + 1 ∨
          k (Fin.last d) = k' (Fin.last d) + 1) with hlast | hk' | hk
      · exact areNeighbors_shiftGridCell_same_last ih hlast hconn
      · exact areNeighbors_shiftGridCell_succ_last hk' hconn
      · exact (areNeighbors_shiftGridCell_succ_last hk (by simpa [Set.union_comm] using hconn)).symm

end ShiftedGrid
end Papers.arxiv_2407_03574
end
