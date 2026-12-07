public section

noncomputable section

open Matrix Polynomial

open scoped InnerProductSpace MatrixOrder

namespace Papers.arxiv_2505_19062

section SpectralEquivalenceAndPCG

variable {I : Type*} [Fintype I]

section DecidablePrecond

variable [DecidableEq I]

theorem posDef_precondMatrix {C S : Matrix I I ℝ} (hC : C.PosDef) (hS : S.PosDef) :
    (precondMatrix C S).PosDef := by
  have ⟨_, _, hU, hSinv⟩ := sqrt_props hC
  simpa [precondMatrix, hSinv.eq] using Matrix.posDef_symmPrecond hS hU

end DecidablePrecond
end SpectralEquivalenceAndPCG
end Papers.arxiv_2505_19062
end
end
