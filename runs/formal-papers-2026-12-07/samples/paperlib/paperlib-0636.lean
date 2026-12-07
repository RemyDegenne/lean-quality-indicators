@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

open scoped Kronecker Matrix NNReal RealInnerProductSpace

namespace ProbabilityTheory

section MatrixNormalLaw

theorem indepBrownianBridgeMatrix_def {Ω : Type*} (T d : ℕ) (W : Fin d → ℝ≥0 → Ω → ℝ) :
    indepBrownianBridgeMatrix T d W =
      fun ω k j ↦ brownianBridge T (W k) (j.1 + 1) ω :=
  rfl

end MatrixNormalLaw
end ProbabilityTheory
end
end
