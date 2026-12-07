@[expose] public section

open Matrix SimpleGraph

namespace InformationTheory

section Neighborhoods

variable {ρ ι ι' F : Type*} [Zero F] [DecidableEq F]

theorem extrinsicMessageDegree_eq_zero_iff [Fintype ρ] (H : Matrix ρ ι F) (S : Finset ι) :
    extrinsicMessageDegree H S = 0 ↔ ∀ c : ρ, vnDegreeIn H c S ≠ 1 := by
  simp [extrinsicMessageDegree, Finset.filter_eq_empty_iff]

end Neighborhoods
end InformationTheory
end
