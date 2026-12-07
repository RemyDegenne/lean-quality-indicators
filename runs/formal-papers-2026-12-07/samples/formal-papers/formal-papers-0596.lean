public section

namespace Papers.arxiv_2205_02749

universe u v

section ProofSearch

variable {P : Type u} {S : Type v}

theorem ColoredProofStep.mem_root_of_mem {star : S} {Φ Φ' : ColoredSequent P S}
    (h : ColoredProofStep star Φ Φ') {ψc : ColoredFormula P S} (hm : ψc ∈ Φ.root) :
    ψc ∈ Φ'.root := by
  cases h with
  | @orStep i _ _ _ _ _ =>
    refine Fin.cases ?_ ?_ i <;> simp [hm]
  | @andLeftStep i _ _ _ _ _ _ _ | @andRightStep i _ _ _ _ _ _ _ =>
    refine Fin.cases ?_ ?_ i <;> simp [hm]
  | diaStep _ _ _ _ => simp [hm]
  | diaStarStep _ _ _ => simp [hm]
  | boxStep _ _ _ _ => simp [hm]
  | nestStep _ _ _ => simp [hm]

end ProofSearch
end Papers.arxiv_2205_02749
end
