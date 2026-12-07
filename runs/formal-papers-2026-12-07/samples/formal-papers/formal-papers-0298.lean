public section

namespace Papers.arxiv_2212_02425

universe u v w m

section MemExtends

variable {T : MemTypeSpec.{u}} {V : ValSpec.{u, v} T} {Block : Type w} {Mem : Type m}

variable (R : RefinedMemoryModel T V Block Mem)

theorem memExtends_empty : MemExtends R R.empty R.empty where
  same_valid _ := Iff.rfl
  same_fresh _ := Iff.rfl
  bounds_sub _ hv := absurd hv (R.not_valid_empty _)
  load_eq _ _ _ _ hl := hl

end MemExtends
end Papers.arxiv_2212_02425
end
