@[expose] public section

open Filter Finset

open scoped BigOperators Topology

namespace Papers.arxiv_2201_07782

section RateObjective

variable {K C : Type*}

theorem exists_contextualRate_eq [Fintype K] [DecidableEq K] [Nontrivial K]
    [Fintype C] [Nonempty C] (F σSq : K → C → ℝ) (πStar : C → K) (p : K → C → ℝ) :
    ∃ k c, k ≠ πStar c ∧ contextualRate F σSq πStar p = rateTerm F σSq πStar p k c :=
  let ⟨kc, hkc, heq⟩ := Finset.exists_mem_eq_inf' (suboptimalPairs_nonempty πStar)
    (fun kc ↦ rateTerm F σSq πStar p kc.1 kc.2)
  ⟨kc.1, kc.2, (mem_suboptimalPairs πStar kc).mp hkc, heq⟩

end RateObjective
end Papers.arxiv_2201_07782
end
