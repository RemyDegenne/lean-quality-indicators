public section

open scoped Finset

namespace PaperLib.Equiv.Perm

open _root_.Equiv (Perm)

open _root_.Equiv.Perm

section PermPopStackSort

@[simp, grind =]
theorem popStackSort_one (n : ℕ) : popStackSort (1 : Perm (Fin n)) = 1 := by
  apply eq_of_ofFn_eq
  rw [ofFn_popStackSort]
  exact (PaperLib.List.popStackSort_eq_self_iff_pairwise_lt_of_nodup
    (List.nodup_ofFn.mpr (1 : Perm (Fin n)).injective)).mpr
    (pairwise_lt_ofFn_iff_eq_one.mpr rfl)

end PermPopStackSort
end PaperLib.Equiv.Perm
end
