public section

open scoped RealInnerProductSpace TensorProduct Matrix

noncomputable section

namespace PaperLib.LieAlgebra

open _root_.LieAlgebra

section FrameFintype

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  {J : Module.End ℝ L} (hJ : IsHermitianLieStructure J)
  {ι : Type*} [Fintype ι] (e : Module.Basis ι ℂ (complexLieSubalgebraOfStructure hJ.toComplex))

theorem frameMetric_posDef_eq_zero_iff (c : ι → ℂ) :
    (∑ i, ∑ j, c i * starRingEnd ℂ (c j) * frameMetric hJ e i j) = 0 ↔ c = 0 := by
  rw [← complexInnerBilin_linearCombination_conj, complexInnerBilin_self_conj_eq_zero_iff]
  have hsum : (∑ i, c i • (e i : ℂ ⊗[ℝ] L)) = ((∑ i, c i • e i :
      complexLieSubalgebraOfStructure hJ.toComplex) : ℂ ⊗[ℝ] L) := by simp
  rw [hsum, ZeroMemClass.coe_eq_zero]
  exact ⟨fun h ↦ funext (Fintype.linearIndependent_iff.mp e.linearIndependent c h),
    fun h ↦ by simp [h]⟩

end FrameFintype
end PaperLib.LieAlgebra
end
end
