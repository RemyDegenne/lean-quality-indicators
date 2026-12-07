public section

noncomputable section

open Function Set Topology

namespace ProbabilityTheory

theorem exists_copula_nonExchangeability_eq_one_third :
    ∃ C : Copula, C.nonExchangeability = 1 / 3 :=
  ⟨_, Copula.nonExchangeability_reflectFst_ordinalMW_one_third⟩

end ProbabilityTheory
end
end
