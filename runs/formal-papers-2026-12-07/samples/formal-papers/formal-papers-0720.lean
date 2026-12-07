public section

namespace Papers.arxiv_2405_14481

namespace LNExpr

@[simp] theorem openBVar_box (irr : Bool) (e U : LNExpr) (k : Nat) :
    (box irr e).openBVar U k = box irr (e.openBVar U k) := by rfl

end LNExpr
end Papers.arxiv_2405_14481
end
