@[expose] public section

namespace VectorLattice

open PaperLib.VectorLattice

section Witnesses

theorem not_isStrongOrderUnit_fst_real_prod : ¬ IsStrongOrderUnit ((1, 0) : ℝ × ℝ) := by
  intro hw; obtain ⟨c, _, hle⟩ := hw.exists_abs_le (0, 1)
  have h2 : |(1 : ℝ)| ≤ c * 0 := hle.2; norm_num at h2

end Witnesses
end VectorLattice
end
