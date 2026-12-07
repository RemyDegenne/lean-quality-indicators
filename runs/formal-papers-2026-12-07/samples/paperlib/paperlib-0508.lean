public section

open scoped Matrix

namespace Matrix

section Defs

variable {R ι κ : Type*} [CommSemiring R] [Fintype κ]

theorem map_comp_mem_linearSolSet {S : Type*} [CommSemiring S] (f : R →+* S)
    {A : Matrix ι κ R} {b : ι → R} {x : κ → R} (hx : x ∈ A.linearSolSet b) :
    (f ∘ x) ∈ (A.map f).linearSolSet (f ∘ b) := by
  rw [mem_linearSolSet_iff] at hx ⊢
  ext i
  simpa only [mulVec, dotProduct, map_apply, Function.comp_apply, map_sum, map_mul] using
    congrArg f (congrFun hx i)

end Defs
end Matrix
end
