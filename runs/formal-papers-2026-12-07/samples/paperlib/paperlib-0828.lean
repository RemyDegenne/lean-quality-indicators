public section

noncomputable section

open Filter Set Submodule UniformSpace

open scoped ComplexConjugate ENNReal InnerProductSpace NNReal TensorProduct Topology

namespace PaperLib.SymmetricFock

universe u

namespace TensorPow

section PreHilbert

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem hasDerivAt_purePow_line (n : ℕ) (h f : H) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ purePow n (h + (t : ℂ) • f))
      (dirDerivPurePow n (h + (t₀ : ℂ) • f) f) t₀ := by
  have hc := (hasDerivAt_purePow_line_complex n h f (t₀ : ℂ)).hasFDerivAt.restrictScalars ℝ
  simpa [Function.comp_def] using hc.comp_hasDerivAt t₀ Complex.ofRealCLM.hasFDerivAt.hasDerivAt

end PreHilbert
end TensorPow
end PaperLib.SymmetricFock
end
end
