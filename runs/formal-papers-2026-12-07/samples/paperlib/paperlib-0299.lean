public section

namespace PaperLib

section CofinalElements

namespace Monoid

theorem IsCofinalElement.mul_left_of_commute {M : Type*} [Monoid M] {m a : M}
    (hm : IsCofinalElement m) (hcomm : Commute m a) : IsCofinalElement (a * m) := by
  rw [← hcomm.eq]
  exact hm.mul_right_of_commute hcomm

end Monoid
end CofinalElements
end PaperLib
end
