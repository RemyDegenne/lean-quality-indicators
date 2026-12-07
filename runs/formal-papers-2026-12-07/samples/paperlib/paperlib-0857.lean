public section

open scoped commutatorElement

namespace Group

section Witnesses

theorem breadth_three_heisenbergGroup_zmod_three :
    Group.breadth 3 (TauCeti.HeisenbergGroup (ZMod 3)) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact breadth_heisenbergGroup_zmod 3

end Witnesses
end Group
end
