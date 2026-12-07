@[expose] public section

open scoped BigOperators

namespace Polymatroid

@[simp] theorem toBasePolymatroid_contract {α : Type*} (P : Polymatroid α) (C : Finset α) :
    (P.contract (C : Set α)).toBasePolymatroid = P.toBasePolymatroid.contract C := by
  classical
  refine BasePolymatroid.ext (by ext e; simp) fun I _ ↦ ?_
  rw [toBasePolymatroid_rk, BasePolymatroid.contract_rk, toBasePolymatroid_rk,
    toBasePolymatroid_rk, Polymatroid.contract_rk, ← Finset.coe_union]
  have hmono : P.rk (C : Set α) ≤ P.rk ((I ∪ C : Finset α) : Set α) :=
    P.rk_mono (by simp)
  omega

end Polymatroid
end
