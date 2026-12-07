public section

namespace Papers.arxiv_2203_09361

open Turing Turing.MultiTapeTM

theorem alciModel_dLevel_iff {kT numStates : ℕ} {QState : Type}
    (atm : MultiTapeATM kT Bool QState) (eS : QState ≃ Fin numStates)
    (w : List Bool) (B : ℕ) (goalVal : Prop) (d : ℕ) (x : ALCINode) :
    (alciModel atm eS w B goalVal).interp (conceptPred (dLevel d)) [x] ↔
      ∃ k p, x = .main (.tree k p) ∧ DLATMReach atm w k ∧ p.length ≤ B + tapeBitsOf kT + 1 ∧
        p.length = d := by
  have hmod : dLevel d % 64 = 3 := cId_mod64 3 d (by omega)
  have hdiv : dLevel d / 64 = d := cId_div64 3 d (by omega)
  have hne : dLevel d ≠ cInitRoot := fun h => by rw [h] at hmod; cases hmod
  have hlt : dLevel d % 64 < 33 := by omega
  cases x with
  | main m =>
    cases m with
    | tree k p =>
      rw [alciModel_atm_tree_iff atm eS w B goalVal hne hlt]
      simp only [atmNodeConcept_def, hmod, hdiv]
      constructor
      · rintro ⟨hr, hle, heq, _⟩; exact ⟨k, p, rfl, hr, hle, heq⟩
      · rintro ⟨_, _, h, hr, hle, heq⟩; cases h; exact ⟨hr, hle, heq, by omega⟩
    | root => simp [alciModel, atmGoalPred_def, conceptPred_def, hne, hmod]
    | _ => simp [alciModel, atmGoalPred_def, conceptPred_def, hne, hlt]
  | _ => simp [alciModel, atmGoalPred_def, conceptPred_def, hne, hlt]

end Papers.arxiv_2203_09361
end
