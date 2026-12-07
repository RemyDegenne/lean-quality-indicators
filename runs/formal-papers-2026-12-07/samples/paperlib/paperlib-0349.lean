@[expose] public section

open CategoryTheory Limits Cardinal

open scoped Ordinal

section GoblotBar

universe u v

namespace Order

lemma barFace_succ_zero {I : Type u} [Preorder I] {p : ℕ} (j : Fin (p + 1))
    (σ : BarSimplex I (p + 1)) : (barFace j.succ σ) 0 = σ 0 := by
  simp [barFace_apply, Fin.succAbove]

end Order
end GoblotBar
end
