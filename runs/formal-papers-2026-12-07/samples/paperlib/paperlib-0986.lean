public section

namespace PaperLib.Computability.Circuit

open Finset MvPolynomial Cslib.Circuits Cslib.Circuits.Arithmetic

section ExtraBounds

variable {K : Type*} {n r : ℕ}

theorem wireSize_subsetLowPartNodesCircuit_le [Field K] (nodes : Fin (r + 1) ↪ K)
    (S : Finset (Fin n)) (d : ℕ) (C : SPCircuit K n) :
    wireSize (subsetLowPartNodesCircuit nodes S d C) ≤
      (r + 1) * (wireSize C + 4 * (n + 1) ^ 2) + (r + 1) + n + 1 := by
  refine (wireSize_sumOnCircuit_le _ _ _).trans ?_
  have hsub : ∀ j : Fin (r + 1),
      wireSize (substCircuit
        (affineInputCircuit id (fun k => if k ∈ S then nodes j else 1) 0) C) ≤
        wireSize C + 4 * (n + 1) ^ 2 := by
    intro j
    refine (wireSize_substCircuit_le _ C).trans ?_
    have haff : ∑ k : Fin n,
        wireSize (affineInputCircuit id (fun k => if k ∈ S then nodes j else 1) (0 : Fin n → K) k) ≤
          n * (3 * n + 4) := by
      calc _ ≤ ∑ _k : Fin n, (3 * n + 4) :=
            sum_le_sum fun k _ => wireSize_affineInputCircuit_le _ _ _ k
        _ = n * (3 * n + 4) := by rw [sum_const, card_fin, smul_eq_mul]
    nlinarith
  have hsum : ∑ j ∈ (univ : Finset (Fin (r + 1))),
      wireSize (substCircuit
        (affineInputCircuit id (fun k => if k ∈ S then nodes j else 1) 0) C) ≤
        (r + 1) * (wireSize C + 4 * (n + 1) ^ 2) := by
    calc _ ≤ ∑ _j ∈ (univ : Finset (Fin (r + 1))), (wireSize C + 4 * (n + 1) ^ 2) :=
          sum_le_sum fun j _ => hsub j
      _ = (r + 1) * (wireSize C + 4 * (n + 1) ^ 2) := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [card_univ, Fintype.card_fin]
  omega

end ExtraBounds
end PaperLib.Computability.Circuit
end
