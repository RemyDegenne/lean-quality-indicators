public section

noncomputable section

open Complex Finset Function Matrix MeasureTheory Filter Topology

open scoped InnerProductSpace ENNReal Real

namespace Papers.arxiv_2511_23257

section PropDerSA

theorem finMatCLM_inner_basisFun {N : ℕ} (A : Matrix (IccInt N) (IccInt N) ℝ) (i j : IccInt N) :
    ⟪EuclideanSpace.basisFun (IccInt N) ℂ i,
      finMatCLM A (EuclideanSpace.basisFun (IccInt N) ℂ j)⟫_ℂ = (A i j : ℂ) := by
  rw [EuclideanSpace.basisFun_inner, finMatCLM_apply]
  rw [Finset.sum_eq_single j]
  · simp [EuclideanSpace.basisFun_apply]
  · intro k _ hk
    simp [EuclideanSpace.basisFun_apply, hk]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

end PropDerSA
end Papers.arxiv_2511_23257
end
end
