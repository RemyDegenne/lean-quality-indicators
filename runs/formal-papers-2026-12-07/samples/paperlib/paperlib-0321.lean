public section

namespace Finset

section ToGroupRing

theorem toGroupRing_union_disjoint {G : Type*} [DecidableEq G] {A B : Finset G}
    (h : Disjoint A B) : (A ∪ B).toGroupRing = A.toGroupRing + B.toGroupRing := by
  rw [toGroupRing_def, toGroupRing_def, toGroupRing_def, sum_union h]

end ToGroupRing
end Finset
end
