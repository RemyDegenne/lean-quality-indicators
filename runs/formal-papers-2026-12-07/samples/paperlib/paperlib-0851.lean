public section

open scoped FinsetFamily symmDiff

namespace Finset

section SymmDiffFamilyCalculus

variable {α : Type*} [DecidableEq α]

theorem subset_symmDiffFamily_iff {S : Finset α} {ℱ 𝒢 : Finset (Finset α)} :
    ℱ ⊆ symmDiffFamily S 𝒢 ↔ symmDiffFamily S ℱ ⊆ 𝒢 := by
  refine ⟨fun h A hA ↦ ?_, fun h A hA ↦ ?_⟩
  · obtain ⟨B, hB, rfl⟩ := mem_symmDiffFamily.mp hA
    obtain ⟨C, hC, hSC⟩ := mem_symmDiffFamily.mp (h hB)
    rwa [← hSC, symmDiff_symmDiff_cancel_left]
  · rw [← symmDiffFamily_symmDiffFamily S ℱ] at hA
    obtain ⟨B, hB, rfl⟩ := mem_symmDiffFamily.mp hA
    exact symmDiff_mem_symmDiffFamily (h hB)

end SymmDiffFamilyCalculus
end Finset
end
