public section

namespace SkewPBWExtension

open Ring

universe u v

variable {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}

theorem IsSigmaDeltaCompatible.isRightPP_of_isSA1 {E : SkewPBWExtension R A n}
    (hE : E.IsSigmaDeltaCompatible) (hSA1 : E.IsSA1) [IsIdempotentCentral R] [IsRightPP R] :
    IsRightPP A := by
  classical
  rw [isRightPP_iff]
  intro f
  let pick : R → R :=
    fun a ↦ (IsRightPP.exists_isIdempotentElem_rightAnnihilator_singleton a).choose
  have hpick_idem : ∀ a : R, IsIdempotentElem (pick a) :=
    fun a ↦ (IsRightPP.exists_isIdempotentElem_rightAnnihilator_singleton a).choose_spec.1
  have hpick_eq : ∀ a : R, rightAnnihilator {a} = Submodule.span Rᵐᵒᵖ {pick a} :=
    fun a ↦ (IsRightPP.exists_isIdempotentElem_rightAnnihilator_singleton a).choose_spec.2
  have hpick_sc : ∀ a : R, IsLeftSemicentral (pick a) :=
    fun a ↦ (isLeftSemicentral_iff_isIdempotentElem).mpr (hpick_idem a)
  let es : List R := (E.coeff f).support.toList.map (fun α ↦ pick (E.coeff f α))
  have hes : ∀ u ∈ es, IsLeftSemicentral u := by
    intro u hu
    obtain ⟨α, _, rfl⟩ := List.mem_map.mp hu
    exact hpick_sc (E.coeff f α)
  let e : R := es.prod
  have he_sc : IsLeftSemicentral e := IsLeftSemicentral.list_prod hes
  have he : IsIdempotentElem e := he_sc.isIdempotentElem
  have hinf : (⨅ u ∈ es, Submodule.span Rᵐᵒᵖ ({u} : Set R)) = Submodule.span Rᵐᵒᵖ {e} :=
    IsLeftSemicentral.iInf_span_op_list hes
  refine ⟨E.toRingHom e, he.map E.toRingHom, le_antisymm (fun g hg ↦ ?_) (fun g hg ↦ ?_)⟩
  · rw [mem_span_singleton_op_iff_mul_eq_self (he.map E.toRingHom)]
    refine E.ext_coeff fun β ↦ ?_
    rw [coeff_mul_toRingHom_left, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hgβ : E.coeff g β ∈ Submodule.span Rᵐᵒᵖ ({e} : Set R) := by
      rw [← hinf, Submodule.mem_iInf]
      intro u
      rw [Submodule.mem_iInf]
      intro hu
      obtain ⟨α, _, rfl⟩ := List.mem_map.mp hu
      rw [← hpick_eq (E.coeff f α), mem_rightAnnihilator]
      rintro _ rfl
      exact (isSA1_iff E).mp hSA1 f g (mem_rightAnnihilator.mp hg f rfl) α β
    exact (mem_span_singleton_op_iff_mul_eq_self he).mp hgβ
  · rw [mem_span_singleton_op_iff_mul_eq_self (he.map E.toRingHom)] at hg
    rw [mem_rightAnnihilator]
    rintro x hx
    rw [Set.mem_singleton_iff.mp hx]
    have hfe : f * E.toRingHom e = 0 := by
      refine (E.coeff_eq_zero_iff _).mp (Finsupp.ext fun α ↦ ?_)
      rw [hE.coeff_mul_toRingHom_of_isIdempotentElem he f α, Finsupp.zero_apply]
      by_cases hα : α ∈ (E.coeff f).support
      · have he_mem : e ∈ rightAnnihilator {E.coeff f α} := by
          rw [hpick_eq (E.coeff f α)]
          have hsub : Submodule.span Rᵐᵒᵖ ({e} : Set R) ≤
              Submodule.span Rᵐᵒᵖ ({pick (E.coeff f α)} : Set R) := by
            rw [← hinf]
            exact iInf₂_le (pick (E.coeff f α))
              (List.mem_map.mpr ⟨α, Finset.mem_toList.mpr hα, rfl⟩)
          exact hsub (Submodule.subset_span (Set.mem_singleton e))
        exact mem_rightAnnihilator.mp he_mem (E.coeff f α) rfl
      · simp only [Finsupp.mem_support_iff, not_not] at hα
        rw [hα, zero_mul]
    rw [← hg, ← mul_assoc, hfe, zero_mul]

end SkewPBWExtension
end
