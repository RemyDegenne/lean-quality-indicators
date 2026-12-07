public section

namespace YangBaxter

section Witnesses

namespace RightBrace

theorem zmod4Op_module_act_ne_zero :
    Module.act (MulOpposite.op (ZMod4LeftBrace.mk 1)) (MulOpposite.op (ZMod4LeftBrace.mk 1)) ≠ 0 ∧
      Module.act (⟨MulOpposite.op (ZMod4LeftBrace.mk 1), Subgroup.mem_top _⟩ :
          IsRightIdeal.toAddSubgroup (⊤ : Subgroup ZMod4LeftBraceᵐᵒᵖ))
        (MulOpposite.op (ZMod4LeftBrace.mk 1)) ≠ 0 := by
  have h1 : Module.act (MulOpposite.op (ZMod4LeftBrace.mk 1))
      (MulOpposite.op (ZMod4LeftBrace.mk 1)) ≠ 0 := by
    intro h; have hv := congrArg (fun x : ZMod4LeftBraceᵐᵒᵖ ↦ x.unop.val) h; revert hv; decide
  exact ⟨h1, fun h ↦ h1 (congrArg Subtype.val h)⟩

end RightBrace
end Witnesses
end YangBaxter
end
