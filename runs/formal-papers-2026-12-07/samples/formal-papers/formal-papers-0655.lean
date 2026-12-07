@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

open scoped MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2403_18528

section InformationFiltrationsAndAdaptedPolicies

namespace GaussianShockSpace

open AttentionLQProblem

variable {n k T : ℕ} {P : AttentionLQProblem n k T} (S : GaussianShockSpace P)

theorem preAttnSigma_mono (attn : Fin T → S.Ω → Fin k → ℝ) {s t : ℕ} (hst : s ≤ t) :
    S.preAttnSigma attn s ≤ S.preAttnSigma attn t := by
  let proj : (Fin k → ℝ) × ({u : Fin T // u.1 < t} → (Fin n → ℝ) × (Fin k → ℝ) × (Fin k → ℝ)) →
      (Fin k → ℝ) × ({u : Fin T // u.1 < s} → (Fin n → ℝ) × (Fin k → ℝ) × (Fin k → ℝ)) :=
    fun h ↦ (h.1, fun u ↦ h.2 ⟨u.1, lt_of_lt_of_le u.2 hst⟩)
  have hproj : Measurable proj :=
    measurable_fst.prodMk (measurable_pi_iff.mpr fun u ↦ by
      let idx : {v : Fin T // v.1 < t} := ⟨u.1, lt_of_lt_of_le u.2 hst⟩
      exact (measurable_pi_apply idx).comp measurable_snd)
  have hcomp : S.historyTuple attn s = proj ∘ S.historyTuple attn t := rfl
  dsimp [preAttnSigma]; rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hproj.comap_le

end GaussianShockSpace
end InformationFiltrationsAndAdaptedPolicies
end Papers.arxiv_2403_18528
end
