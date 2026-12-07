@[expose] public section

universe u

open scoped Cardinal Ordinal

open Cardinal FirstOrder FirstOrder.Language Ordinal

namespace LaverDef

section Absoluteness

theorem rank_insert_transitiveClosure_lt {x : ZFSet.{u}} {δ : Ordinal.{u}}
    (hδ : Order.IsSuccLimit δ) (hx : x.rank < δ) :
    (insert x x.transitiveClosure).rank < δ := by
  rw [ZFSet.rank_insert, ZFSet.rank_transitiveClosure]
  exact max_lt (hδ.succ_lt hx) hx

end Absoluteness
end LaverDef
end
