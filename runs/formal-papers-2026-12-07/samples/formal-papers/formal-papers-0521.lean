@[expose] public section

namespace Papers.arxiv_2403_17282

universe u v w

namespace ObjFreeCategory

section Basic

variable {C : Type u} (𝒞 : ObjFreeCategory C)

theorem comp?_self_of_isIdentity {e : C} (he : 𝒞.IsIdentity e) : 𝒞.comp? e e = some e :=
  PartialBinaryAlgebra.ObjFreeCategory.comp?_self_of_isIdentity 𝒞 he

end Basic
end ObjFreeCategory
end Papers.arxiv_2403_17282
end
