@[expose] public section

open QuadraticMap TauCeti.QuadraticMap

open scoped TensorProduct

namespace QuadraticForm

section CharTwoCartanDieudonne

variable {K : Type*} [Field K] [CharP K 2]

theorem exists_reflectionOrthogonal_list_prod_eq_of_infinite [Infinite K] {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) (g : orthogonalGroup Q) :
    ∃ l : List (orthogonalGroup Q),
      (∀ r ∈ l, ∃ (v : V) (_ : Invertible (Q v)), reflectionOrthogonal Q v = r) ∧ l.prod = g :=
  let ⟨s, hs⟩ := Infinite.exists_subset_card_eq K 4
  exists_reflectionOrthogonal_list_prod_eq_of_charTwo hQ ⟨s, hs.ge⟩ g

end CharTwoCartanDieudonne
end QuadraticForm
end
