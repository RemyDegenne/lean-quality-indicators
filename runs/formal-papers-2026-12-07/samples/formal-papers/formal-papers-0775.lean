@[expose] public section

namespace Papers.arxiv_2506_20429

section VectorAlgebras

namespace CircularPlane

@[simp] theorem nnratCast_toVec (q : ℚ≥0) :
    (q : CircularPlane).toVec = (q : ℝ) • unitVec := rfl

end CircularPlane
end VectorAlgebras
end Papers.arxiv_2506_20429
end
