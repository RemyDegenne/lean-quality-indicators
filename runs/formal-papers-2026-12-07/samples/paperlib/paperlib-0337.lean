public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Matrix

section KernelProjector

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

theorem kernelProjector_eq_kernelIsometry_mul_conjTranspose {ρ : Matrix m m 𝕜}
    (hρ : ρ.PosSemidef) :
    kernelProjector hρ = kernelIsometry hρ * (kernelIsometry hρ)ᴴ := by
  rw [kernelProjector_def, ← supportIsometry_proj_add_kernelIsometry_proj hρ, add_sub_cancel_left]

end KernelProjector
end Matrix
end
end
