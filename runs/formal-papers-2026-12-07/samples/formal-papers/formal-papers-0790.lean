public section

namespace Papers.arxiv_2208_07840

open MeasureTheory ProbabilityTheory TauCeti.Probability

open scoped BigOperators Matrix ComplexOrder

theorem posSemidef_spatialCorrelationMatrix (N N_H : ℕ) (d_H d_V : ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    (spatialCorrelationMatrix N N_H d_H d_V lam).PosSemidef := by
  have hC := posSemidef_spatialCorrelationMatrix_complex N N_H d_H d_V hlam
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hC ⊢
  refine ⟨?_, ?_⟩
  · ext p q; simp [Matrix.conjTranspose_apply, spatialCorrelationEntry_comm]
  · intro x
    have hnonneg := hC.2 (fun p ↦ (x p : ℂ))
    have hcast :
        ((star x ⬝ᵥ (spatialCorrelationMatrix N N_H d_H d_V lam *ᵥ x) : ℝ) : ℂ) =
          star (fun p ↦ (x p : ℂ)) ⬝ᵥ
            (((spatialCorrelationMatrix N N_H d_H d_V lam).map Complex.ofReal) *ᵥ
              (fun p ↦ (x p : ℂ))) := by
      simp [dotProduct, Matrix.mulVec]
    exact Complex.zero_le_real.mp (hcast ▸ hnonneg)

end Papers.arxiv_2208_07840
end
