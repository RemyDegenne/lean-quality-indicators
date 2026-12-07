@[expose] public section

namespace Papers.arxiv_1210_1627

namespace Ring

section PerturbationEquivalence

variable {R : Type*} [Ring R]

theorem perturbation_tfae {a δa : R} (ha : IsGroupInvertible a)
    (hbar : IsGroupInvertible (a + δa)) :
    [IsCompl (Submodule.span Rᵐᵒᵖ ({a + δa} : Set R))
        (Submodule.span Rᵐᵒᵖ ({1 - a * drazinInverse a} : Set R)) ∧
      IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R))
        (Submodule.span Rᵐᵒᵖ ({1 - (a + δa) * drazinInverse (a + δa)} : Set R)) ∧
      IsCompl (Submodule.span R ({a + δa} : Set R))
        (Submodule.span R ({1 - a * drazinInverse a} : Set R)) ∧
      IsCompl (Submodule.span R ({a} : Set R))
        (Submodule.span R ({1 - (a + δa) * drazinInverse (a + δa)} : Set R)),
      IsUnit (pertK a (a + δa)),
      IsStablePerturbation a (drazinInverse a) (a + δa) ∧
        Disjoint (Submodule.span R ({a + δa} : Set R))
          (Submodule.span R ({1 - a * drazinInverse a} : Set R)) ∧
        IsUnit (1 + δa * drazinInverse a)].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨hc1, hc2, hc3, hc4⟩
    exact isUnit_pertK_of_compl_spans ha hbar hc1 hc2 hc3 hc4
  tfae_have 2 → 3 := isStablePerturbation_and_isUnit_of_isUnit_pertK ha hbar
  tfae_have 3 → 1 := by
    rintro ⟨hstab, hdisjL, hv⟩
    change IsUnit (1 + δa * drazinInverse a) at hv
    have hu : IsUnit (1 + drazinInverse a * δa) :=
      (isUnit_one_add_mul_comm_iff (drazinInverse a) δa).mpr hv
    set p := a * drazinInverse a
    set uInv := Ring.inverse (1 + drazinInverse a * δa)
    set vInv := Ring.inverse (1 + δa * drazinInverse a)
    have hsplitR : (1 : R) = (a + δa) * (drazinInverse a * vInv) + (1 - p) * vInv := by
      have hid : 1 + δa * drazinInverse a = (a + δa) * drazinInverse a + (1 - p) := by
        rw [add_mul]; noncomm_ring
      calc (1 : R) = (1 + δa * drazinInverse a) * vInv := (Ring.mul_inverse_cancel _ hv).symm
        _ = ((a + δa) * drazinInverse a + (1 - p)) * vInv := by rw [hid]
        _ = (a + δa) * (drazinInverse a * vInv) + (1 - p) * vInv := by noncomm_ring
    have hc1 : IsCompl (Submodule.span Rᵐᵒᵖ ({a + δa} : Set R))
        (Submodule.span Rᵐᵒᵖ ({1 - p} : Set R)) := by
      refine isCompl_right_iff_disjoint_and_one_mem.mpr ⟨?_, ?_⟩
      · simpa only [isStablePerturbation_iff] using hstab
      · have hm := Submodule.add_mem_sup
          (mul_right_mem_span_singleton_right (a + δa) (drazinInverse a * vInv))
          (mul_right_mem_span_singleton_right (1 - p) vInv)
        rwa [← hsplitR] at hm
    have hsplitL : (1 : R) = (uInv * drazinInverse a) * (a + δa) + uInv * (1 - p) := by
      have hid : 1 + drazinInverse a * δa = drazinInverse a * (a + δa) + (1 - p) := by
        simp only [p]; rw [mul_add, (commute_drazinInverse a).eq]; noncomm_ring
      calc (1 : R) = uInv * (1 + drazinInverse a * δa) := (Ring.inverse_mul_cancel _ hu).symm
        _ = uInv * (drazinInverse a * (a + δa) + (1 - p)) := by rw [hid]
        _ = (uInv * drazinInverse a) * (a + δa) + uInv * (1 - p) := by noncomm_ring
    have hc3 : IsCompl (Submodule.span R ({a + δa} : Set R))
        (Submodule.span R ({1 - p} : Set R)) := by
      refine isCompl_left_iff_disjoint_and_one_mem.mpr ⟨hdisjL, ?_⟩
      have hm := Submodule.add_mem_sup
        (mul_left_mem_span_singleton_left (uInv * drazinInverse a) (a + δa))
        (mul_left_mem_span_singleton_left uInv (1 - p))
      rwa [← hsplitL] at hm
    obtain ⟨hc2, hc4⟩ := isCompl_a_one_sub_mul_drazinInverse_perturbed ha hbar hstab hv
    exact ⟨hc1, hc2, hc3, hc4⟩
  tfae_finish

end PerturbationEquivalence
end Ring
end Papers.arxiv_1210_1627
end
