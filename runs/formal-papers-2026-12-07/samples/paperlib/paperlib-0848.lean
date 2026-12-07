@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability WithLp

open scoped BigOperators ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

section RegularityFunctionals

variable {N S : ℕ}

theorem abs_graphCenteredRowVec_le_graphMaxAbsCenteredRowSum (W : Matrix (Fin N) (Fin N) ℝ)
    (i : Fin N) :
    |graphCenteredRowVec W i| ≤ graphMaxAbsCenteredRowSum W := by
  have h : ‖graphCenteredRowVec W i‖₊ ≤
      Finset.univ.sup fun j : Fin N ↦ ‖graphCenteredRowVec W j‖₊ :=
    Finset.le_sup (f := fun j : Fin N ↦ ‖graphCenteredRowVec W j‖₊) (Finset.mem_univ i)
  simpa only [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    graphMaxAbsCenteredRowSum_def] using h

end RegularityFunctionals
end ProbabilityTheory
end
end
