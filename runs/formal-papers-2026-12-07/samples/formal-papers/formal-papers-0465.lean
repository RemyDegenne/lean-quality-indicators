public section

namespace Papers.arxiv_2410_07957

@[simp] theorem a16Cocycle_e₂_e₄ (α₁ α₂ : ℂ) :
    a16Cocycle α₁ α₂ CommAssoc4Vec.e₂ CommAssoc4Vec.e₄ = ⟨0, 0, α₁, α₂⟩ := by
  change vec4SkewBilin .a16 _ _ _ _ _ _ _ _ = _; simp

end Papers.arxiv_2410_07957
end
