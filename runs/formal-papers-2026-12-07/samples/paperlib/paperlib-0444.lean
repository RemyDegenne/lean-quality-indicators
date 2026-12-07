@[expose] public section

namespace List

section OrderKTokens

variable {α : Type*}

variable [DecidableEq α]

@[simp, grind =] theorem count_self_reconstructOrderK (b : α) {k : ℕ}
    (tokens : List (OrderKToken α b k)) (i : Fin k) :
    (reconstructOrderK b tokens i).count b =
      (tokens.map (Option.elim · k fun p ↦ p.1.1)).sum + i.1 := by
  induction tokens with
  | nil => simp
  | cons t ts ih =>
    cases t with
    | none => simp [count_append, ih, Nat.add_assoc]
    | some pa =>
      rcases pa with ⟨rem, x⟩
      simp only [reconstructOrderK_cons_some, count_append, count_replicate_self,
        count_cons_of_ne x.2, ih, map_cons, Option.elim_some, sum_cons]; omega

end OrderKTokens
end List
end
