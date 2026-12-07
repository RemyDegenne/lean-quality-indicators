public section

noncomputable section

namespace Papers.arxiv_2609_07265

open Filter Finset Matrix ODE Set Topology

open scoped ContDiff Matrix

section FluxCrossSection

namespace FluxCrossSection

variable {n m p dα : ℕ} {κ R : Type*} {M : MassActionNetwork (Fin n) κ (Fin m) R}
  {P : ReactionPartition m p} (CS : FluxCrossSection M P dα)

theorem disjoint_inv_diagonal_linPart_partMatrix {α₀ : Fin dα → ℝ} (hα₀ : α₀ ∈ CS.domain) :
    Disjoint
      (LinearMap.range
        ((Matrix.diagonal (CS.toFun α₀)⁻¹).mulVecLin.comp CS.linPart.toLinearMap))
      (LinearMap.range P.partMatrix.mulVecLin) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨q, rfl⟩ ⟨t, ht⟩
  have heq : CS.linPart q = CS.toFun α₀ * (P.partMatrix *ᵥ t) := by
    ext j
    have hj := congrFun ht.symm j
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, ContinuousLinearMap.coe_coe,
      Matrix.mulVec_diagonal, Pi.inv_apply] at hj
    have hne := posOrthant_ne_zero (CS.toFun_mem_posOrthant hα₀) j
    calc CS.linPart q j = CS.toFun α₀ j * ((CS.toFun α₀ j)⁻¹ * CS.linPart q j) := by field_simp
      _ = CS.toFun α₀ j * (P.partMatrix *ᵥ t) j := by rw [hj]
  rw [(CS.eq_zero_of_linPart_eq_mul_partMatrix hα₀ heq).1, map_zero]

end FluxCrossSection
end FluxCrossSection
end Papers.arxiv_2609_07265
end
end
