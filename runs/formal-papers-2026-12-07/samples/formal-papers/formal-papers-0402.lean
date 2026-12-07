public section

namespace Papers.arxiv_2305_16773

open Finset

section ExaChains

@[simp] theorem chainsExa_src (a : Fin 8) :
    chainsExa.src a = ![0, 1, 2, 3, 3, 3, 1, 3] a := by
  rw [chainsExa]

end ExaChains
end Papers.arxiv_2305_16773
end
