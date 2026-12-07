public section

namespace Papers.arxiv_2308_05357

open Matrix Finset

open scoped Kronecker

@[simp] public theorem dirPermOne_apply (d₂ d₁ c : ZMod 2) :
    dirPermOne (d₂, d₁, c) = (d₁, c + (d₁ + d₂), c) := by rfl

end Papers.arxiv_2308_05357
end
