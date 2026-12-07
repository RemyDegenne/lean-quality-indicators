@[expose] public section

namespace AlgebraicGeometry.Arakelov.CovectorVolume

universe u v

section SmallMinimaComparison

variable {ι : Type u} [Fintype ι] {ι₁ : Type u} {ι₂ : Type v} [Fintype ι₁] [Fintype ι₂]

theorem weightedSmallVectors_neg_mem {w : ι → ℝ} {R : ℝ} {n : ι → ℤ}
    (hn : n ∈ weightedSmallVectors w R) : -n ∈ weightedSmallVectors w R := by
  rw [weightedSmallVectors_mem_Icc_iff] at hn ⊢
  intro i
  obtain ⟨hl, hu⟩ := hn i
  rw [Pi.neg_apply]
  omega

end SmallMinimaComparison
end AlgebraicGeometry.Arakelov.CovectorVolume
end
