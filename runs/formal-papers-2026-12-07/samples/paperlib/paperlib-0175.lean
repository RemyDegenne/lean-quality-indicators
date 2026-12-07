@[expose] public section

namespace ProperCone

universe u v

section SymmetricCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem IsSymmetricCone.isRegular {K : ProperCone ℝ E} (h : K.IsSymmetricCone) : K.IsRegular :=
  isRegular_iff.mpr ⟨h.isSalient, h.isSolid⟩

end SymmetricCone
end ProperCone
end
