public section

open scoped TensorProduct DirectSum

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace TauCeti

universe u v v'

section LambdaStructure

variable {k : Type u} {G : Type v} {H : Type v'} [Field k] [Monoid G] [Monoid H]

theorem repRing_exteriorPower_biprod (V W : FDRep k G) (n : ℕ) :
    (SplitK0.of ((V ⊞ W).exteriorPower n) : repRing k G) =
      ∑ p ∈ Finset.antidiagonal n,
        SplitK0.of (V.exteriorPower p.1) * SplitK0.of (W.exteriorPower p.2) := by
  let F : Fin (n + 1) → FDRep k G := fun i ↦ V.exteriorPower i ⊗ W.exteriorPower (n - i)
  have eProd : Representation.Equiv (V ⊞ W).ρ (Representation.prod V.ρ W.ρ) :=
    FDRep.isoToEquiv (prodIsoBiprod V W).symm
  have eExt : Representation.Equiv (Representation.directSum fun i : Fin (n + 1) ↦ (F i).ρ)
      ((V ⊞ W).exteriorPower n).ρ :=
    (Representation.exteriorPowerProdEquiv V.ρ W.ρ n).trans (eProd.symm.exteriorPower n)
  have hIso : FDRep.of (Representation.directSum fun i : Fin (n + 1) ↦ (F i).ρ) ≅
      (V ⊞ W).exteriorPower n :=
    eExt.toLinearEquiv.toFDRepIso fun g x ↦ LinearMap.congr_fun (eExt.isIntertwining' g) x
  rw [← SplitK0.of_congr hIso, splitK0_of_directSum (n + 1) F,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (SplitK0.of (V.exteriorPower i) : repRing k G) *
        SplitK0.of (W.exteriorPower j)) n,
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ (SplitK0.of_mul_of _ _).symm

end LambdaStructure
end TauCeti
end
