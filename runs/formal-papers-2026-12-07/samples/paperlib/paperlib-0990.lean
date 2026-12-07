public section

namespace PaperLib

namespace TermRewriting

open FirstOrder FirstOrder.Language

section PositionsAndContexts

variable {L : Language} {V W : Type*}

theorem subtermAt_subst_of_not_isVar {t s : L.Term V} {p : List ℕ}
    (hp : subtermAt t p = some s) (_hnv : ¬ IsVar s) (σ : V → L.Term W) :
    subtermAt (t.subst σ) p = some (s.subst σ) := by
  induction p generalizing t with
  | nil =>
    simp only [subtermAt_nil, Option.some.injEq] at hp
    subst hp
    simp
  | cons i p ih =>
    cases t with
    | var x => simp at hp
    | func f ts =>
      simp only [subtermAt_func_cons] at hp
      split at hp
      · next h =>
        simp [Term.subst, subtermAt_func_cons, h, ih hp]
      · simp at hp

end PositionsAndContexts
end TermRewriting
end PaperLib
end
