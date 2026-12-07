@[expose] public section

open scoped Matrix Topology

open Filter

namespace GeneralizedPatternSequence

section UnweightedDeBruijn

theorem hasEigenvalue_unweightedDeBruijnMatrix {b l : ℕ} (hb : 1 < b) (hl : 1 ≤ l) :
    Module.End.HasEigenvalue (Matrix.toLin' (unweightedDeBruijnMatrix b l)) (b : ℂ) := by
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := fun _ ↦ 1) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    simpa [Matrix.toLin'_apply'] using unweightedDeBruijnMatrix_mulVec_ones hb hl
  · intro h0
    have hval := congr_fun h0 ⟨0, pow_pos (by omega) _⟩
    simp at hval

end UnweightedDeBruijn
end GeneralizedPatternSequence
end
