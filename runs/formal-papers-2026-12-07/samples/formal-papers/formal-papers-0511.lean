public section

open scoped BigOperators Polynomial Matrix

namespace Papers.arxiv_2508_17743

section HookImmanant

variable {V R : Type*} [Fintype V] [CommRing R]

theorem hookImmanantPoly_of_card_lt [Nonempty V] [DecidableEq V] {k : ℤ}
    (hk : (Fintype.card V : ℤ) < k) (M : Matrix V V R) : hookImmanantPoly k M = 0 := by
  rw [hookImmanantPoly_def, hookImmanant_of_card_lt hk]

end HookImmanant
end Papers.arxiv_2508_17743
end
