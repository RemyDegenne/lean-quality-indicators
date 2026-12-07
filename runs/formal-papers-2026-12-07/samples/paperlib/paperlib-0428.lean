public section

namespace HilbertTensor

section SpatialComultiplications

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

theorem rightSpatialComul_def (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) (x : H →L[𝕜] H) :
    rightSpatialComul W x = W.adjoint ∘L mapL (.id 𝕜 H) x ∘L W := by rfl

end SpatialComultiplications
end HilbertTensor
end
