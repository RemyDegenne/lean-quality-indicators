@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set

open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2210_05319

section DiscreteODESystem

theorem not_isDiscreteFuzzySolution_frozen_pos (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (q : ℝ) :
    ¬ IsDiscreteFuzzySolution φ q 1 (0 : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (fun _ ↦ EuclideanSpace.single 0 1) (fun _ ↦ 0)
      (fun _ _ ↦ EuclideanSpace.single 0 1) := by
  intro hsol
  let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hd₁ : HasDerivWithinAt (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) u (Set.Icc 0 1) 0 :=
    hsol.deriv_pos 0 ⟨le_rfl, zero_le_one⟩ 0
  have hd₀ : HasDerivWithinAt (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) 0 (Set.Icc 0 1) 0 :=
    hasDerivWithinAt_const 0 (Set.Icc 0 1) 0
  have hclm := (uniqueDiffOn_Icc zero_lt_one).eq ⟨le_rfl, zero_le_one⟩ hd₁ hd₀
  have heq : u = 0 := by simpa using DFunLike.congr_fun hclm 1
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) heq; simp [u] at h0

end DiscreteODESystem
end Papers.arxiv_2210_05319
end
end
