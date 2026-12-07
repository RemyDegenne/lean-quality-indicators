public section

namespace PaperLib.BiIntLogic

universe u v w

namespace BiIntProvable

section Calculus

variable {V : Type u} {φ ψ χ : BiIntFormula V}

theorem excl_anti_right (χ : BiIntFormula V) (h : BiIntProvable (φ.imp ψ)) :
    BiIntProvable ((χ.excl ψ).imp (χ.excl φ)) :=
  .res (imp_trans (.axE1 χ φ)
    (.mp (.mp (.axD3 φ (χ.excl φ) (ψ.or (χ.excl φ)))
      (imp_trans h (.axD1 ψ (χ.excl φ))))
      (.axD2 ψ (χ.excl φ))))

end Calculus
end BiIntProvable
end PaperLib.BiIntLogic
end
