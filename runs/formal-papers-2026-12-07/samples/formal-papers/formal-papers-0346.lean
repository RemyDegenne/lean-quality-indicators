public section

namespace Papers.arxiv_2608_05056

open Finset SimpleGraph

section PairingAndBoxes

theorem evenCenter_eq_self_of_castHom_eq_zero {n : ℕ} (heven : Even n) {x : ZMod n}
    (hx : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) x = 0) :
    evenCenter heven x = x := by
  simp [evenCenter_def, hx]

end PairingAndBoxes
end Papers.arxiv_2608_05056
end
