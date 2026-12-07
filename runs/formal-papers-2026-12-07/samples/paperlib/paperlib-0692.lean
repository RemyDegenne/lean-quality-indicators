public section

namespace PaperLib.KrasnerNaryHyperring

open CanonicalNaryHypergroup CommKrasnerNaryHyperring NaryHyperop

namespace NaryLocalization

section Algebra

variable {m n : ℕ} {H : Type*} [Zero H] [Neg H] [One H] [CommKrasnerNaryHyperring m n H]

variable {S : NaryMulSubset m n H} [S.IsUnital]

@[simp]
theorem mulN_mk (a : Fin n → H) (s : Fin n → S) :
    HyperMulN.mulN (fun i : Fin n ↦ mk S (a i) (s i)) =
      mk S (HyperMulN.mulN a)
        ⟨HyperMulN.mulN (fun i ↦ (s i).1), S.mulN_mem (fun i ↦ (s i).2)⟩ := by
  change locListProd₂ (List.ofFn fun i : Fin n ↦ mk S (a i) (s i)) = _
  rw [locListProd₂_ofFn_mk]
  refine mk_eq_of_mul₂_eq ?_
  dsimp only
  rw [CommKrasnerNaryHyperring.mulN_eq_listProd a,
    CommKrasnerNaryHyperring.mulN_eq_listProd (fun i ↦ (s i).1)]

end Algebra
end NaryLocalization
end PaperLib.KrasnerNaryHyperring
end
