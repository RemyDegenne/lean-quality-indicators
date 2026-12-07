public section

namespace PaperLib.Order

open Set OrderDual

section SubsetPreorders

variable {α : Type*} [Preorder α]

lemma isAntichain_maximals {β : Type*} [PartialOrder β] (S : Set β) :
    IsAntichain (· ≤ ·) {y | Maximal (· ∈ S) y} := by
  intro x hx y hy hne hxy
  exact hne (hx.eq_of_le hy.1 hxy)

end SubsetPreorders
end PaperLib.Order
end
