public section

namespace Papers.arxiv_2602_03525

open Finset

section PeelingAndQuery

variable {K : Type*} {m F : ℕ}

@[simp]
theorem reverseAssign_cons (H : K → Finset (Fin m)) (f : K → BitVec F)
    (p : K × Fin m) (rest : List (K × Fin m)) (T₀ : Fin m → BitVec F) :
    reverseAssign H f (p :: rest) T₀ =
      Function.update (reverseAssign H f rest T₀) p.2
        (f p.1 ^^^ xorFold (reverseAssign H f rest T₀) ((H p.1).erase p.2)) := by
  simp [reverseAssign]

end PeelingAndQuery
end Papers.arxiv_2602_03525
end
