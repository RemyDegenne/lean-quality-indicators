@[expose] public section

namespace Optimization.Qubo

section Witnesses

theorem exists_isExtremeNonnegQuadForm_binomial_fin_four :
    IsExtremeNonnegQuadForm
      (quadFormTripleSym (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2)
        (by decide : (1 : Fin 4) ≠ 2)) ∧
    IsExtremeNonnegQuadForm (quadFormBinomial (Finset.univ : Finset (Fin 4)) (fun _ ↦ true) 1) :=
  ⟨isExtremeNonnegQuadForm_quadFormTripleSym _ _ _,
    isExtremeNonnegQuadForm_quadFormBinomial (fun _ ↦ true) (by omega) (by simp)⟩

end Witnesses
end Optimization.Qubo
end
