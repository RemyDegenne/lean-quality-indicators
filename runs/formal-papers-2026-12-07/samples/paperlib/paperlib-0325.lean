@[expose] public section

open scoped BigOperators ENNReal

open MeasureTheory

namespace ProbabilityTheory

section BinomialCost

lemma binomCostWeight_singleton {α : Type*} (a : α) (p : ℝ) (w : ({a} : Finset α) → Bool) :
    binomCostWeight ({a} : Finset α) p w =
      if w ⟨a, Finset.mem_singleton_self a⟩ then p else 1 - p := Fintype.prod_unique _

end BinomialCost
end ProbabilityTheory
end
