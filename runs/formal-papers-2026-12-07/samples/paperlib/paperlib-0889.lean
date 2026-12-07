@[expose] public section

namespace CategoryTheory

open scoped Sesquicategory BoxCategory

universe w₃ w₂ v u

attribute [instance] PseudoGrayCategory.isIso_interchange

namespace OplaxGrayCategory

section NonStrictModel

namespace NonStrictGray

theorem not_strictThreeCategory_nonStrictGray :
    ¬ ∃ (h : StrictThreeCategory.{0, 0, 0} NonStrictGray),
      h.toOplaxGrayCategory = instOplaxGrayCategory := by
  rintro ⟨h, hh⟩
  exact not_pseudoGrayCategory_nonStrictGray ⟨@StrictThreeCategory.toPseudoGrayCategory _ h, hh⟩

end NonStrictGray
end NonStrictModel
end OplaxGrayCategory
end CategoryTheory
end
