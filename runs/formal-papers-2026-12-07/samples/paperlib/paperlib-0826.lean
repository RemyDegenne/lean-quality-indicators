public section

open Finset

namespace PaperLib.Nat

theorem isEulerIdoneal_iff_mem_eulerIdonealFinset_or_residualIdonealSet {n : ℕ} :
    IsEulerIdoneal n ↔ n ∈ eulerIdonealFinset ∨ n ∈ residualIdonealSet := by
  rw [mem_residualIdonealSet_iff]
  by_cases hmem : n ∈ eulerIdonealFinset
  · exact ⟨fun _ ↦ Or.inl hmem, fun _ ↦ isEulerIdoneal_of_mem_eulerIdonealFinset hmem⟩
  · exact ⟨fun hn ↦ Or.inr ⟨hn, hmem⟩, fun h ↦ h.elim (fun hm ↦ False.elim (hmem hm)) And.left⟩

end PaperLib.Nat
end
