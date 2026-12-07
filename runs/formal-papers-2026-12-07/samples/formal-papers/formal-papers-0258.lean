public section

namespace Papers.arxiv_2110_11836

open Cslib.DataStructure.SearchTree

section PartitionSort

theorem mapPermInv_inv {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k < n) :
    mapPermInv π⁻¹ (mapPermInv π k) = k := by
  simp only [mapPermInv, hk, ↓reduceDIte, (π⁻¹ ⟨k, hk⟩).isLt, inv_inv, Fin.eta]
  exact congrArg Fin.val (π.apply_symm_apply ⟨k, hk⟩)

end PartitionSort
end Papers.arxiv_2110_11836
end
