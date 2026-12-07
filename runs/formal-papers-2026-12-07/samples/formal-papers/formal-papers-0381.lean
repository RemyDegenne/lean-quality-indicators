public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal

namespace Papers.arxiv_2606_09698

section Identifiability

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem isLawIdentifiableChannel_iff_isInputIdentifiableChannel [Finite X]
    [DiscreteMeasurableSpace X] {κ : Kernel X Y} [IsMarkovKernel κ] :
    IsLawIdentifiableChannel κ ↔ IsInputIdentifiableChannel κ := by
  cases nonempty_fintype X
  refine ⟨fun h ↦ h.isInputIdentifiableChannel, ?_⟩
  rw [isLawIdentifiableChannel_iff, isInputIdentifiableChannel_iff, Fintype.linearIndependent_iff]
  intro h μ₁ μ₂ h₁ h₂ hcomp
  have hreal_bind : ∀ (μ : Measure X) [IsProbabilityMeasure μ] (B : Set Y),
      MeasurableSet B → (κ ∘ₘ μ).real B = ∑ x : X, μ.real {x} * (κ x).real B := fun μ _ B hB ↦ by
    rw [Measure.real, Measure.bind_apply hB κ.aemeasurable, lintegral_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [ENNReal.toReal_mul, mul_comm, Measure.real, Measure.real]
  have hzero : ∑ x : X, (μ₁.real {x} - μ₂.real {x}) •
      (fun B : {B : Set Y // MeasurableSet B} ↦ (κ x).real B.1) = 0 := by
    ext ⟨B, hB⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib, ← @hreal_bind μ₁ h₁ B hB, ← @hreal_bind μ₂ h₂ B hB, hcomp, sub_self]
  have coeff_eq : ∀ x : X, μ₁.real {x} = μ₂.real {x} :=
    fun x ↦ sub_eq_zero.1 (h (fun x' ↦ μ₁.real {x'} - μ₂.real {x'}) hzero x)
  rw [measure_eq_sum_real_dirac μ₁, measure_eq_sum_real_dirac μ₂]
  simp_rw [coeff_eq]

end Identifiability
end Papers.arxiv_2606_09698
end
