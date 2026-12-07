public section

namespace PaperLib

namespace BasicHoop

namespace MVClosure

section MaximalFilterEmbedding

variable {A : Type*}

variable [BasicHoop A]

@[simp, grind =] lemma equivPosSlice_symm_apply (hW : IsWajsbergHoop A)
    (x : @BLAlgebra.IsFilter.toZeroFreeSubreduct (MVClosure A) (toBLAlgebra hW) (posSlice A)
      (@BLAlgebra.IsMaximalFilter.isFilter (MVClosure A) (toBLAlgebra hW) (posSlice A)
        (isMaximalFilter_posSlice hW))) :
    (@BasicHoop.Equiv.symm A _ inferInstance
      (@BLAlgebra.ZeroFreeSubreduct.instBasicHoop (MVClosure A) (toBLAlgebra hW) _)
      (equivPosSlice hW)) x = x.1.val := rfl

end MaximalFilterEmbedding
end MVClosure
end BasicHoop
end PaperLib
end
