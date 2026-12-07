public section

noncomputable section

namespace Papers.arxiv_2305_17568

open MeasureTheory ProbabilityTheory

open scoped BigOperators ENNReal NNReal Topology

section TDSubroutine

variable {n : ℕ} {S A : Fin n → Type*}

variable [∀ j, Fintype (S j)] [∀ j, Fintype (A j)]

@[simp]
theorem tdEvalSubroutine_succ [∀ j, DecidableEq (S j)] [∀ j, DecidableEq (A j)]
    (mdp : MultiAgentCMDP n S A) (κ : ℕ) (i : Fin n) (r : S i × A i → ℝ) (η : ℕ → ℝ)
    (z : ℕ → GlobalState S × GlobalAction A) (k : ℕ) :
    tdEvalSubroutine mdp κ i r η z (k + 1) =
      tdStep (localStateActionProj mdp κ i) (fun sa ↦ r (sa.1 i, sa.2 i)) mdp.discount (η k)
        (tdEvalSubroutine mdp κ i r η z k) (z k) (z (k + 1)) :=
  tdIterates_succ (localStateActionProj mdp κ i) _ mdp.discount _ _ _ k

end TDSubroutine
end Papers.arxiv_2305_17568
end
end
