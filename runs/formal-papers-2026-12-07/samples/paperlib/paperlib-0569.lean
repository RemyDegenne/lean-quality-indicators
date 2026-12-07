@[expose] public section

open Filter Set Topology

open scoped BoundedContinuousFunction OnePoint

section FortAndRealWitnesses

open TopologicalSpace

theorem OnePoint.not_isPPoint_infty_of_infinite {D : Type*} [TopologicalSpace D]
    [DiscreteTopology D] [Infinite D] : ¬ IsPPoint (∞ : OnePoint D) := by
  intro hP
  let ι : ℕ ↪ D := Infinite.natEmbedding D
  let U : ℕ → Set (OnePoint D) := fun n ↦ ({(ι n : OnePoint D)} : Set (OnePoint D))ᶜ
  have hU_open : ∀ n, IsOpen (U n) ∧ (∞ : OnePoint D) ∈ U n := fun n ↦ ⟨by
    have himg : U n = ((↑) '' ({ι n} : Set D))ᶜ := by simp [U]
    rw [himg, OnePoint.isOpen_compl_image_coe]
    exact ⟨isClosed_discrete _, isCompact_singleton⟩, by simp [U, OnePoint.infty_ne_coe]⟩
  obtain ⟨V, hVU, hVo, hinfV⟩ :=
    mem_nhds_iff.mp (isPPoint_iff_forall_isOpen_iInter_mem_nhds.mp hP U hU_open)
  have hfin : (((↑) ⁻¹' V : Set D)ᶜ).Finite :=
    (((OnePoint.isOpen_iff_of_mem hinfV).mp hVo).2).finite_of_discrete
  have hrange_sub : Set.range ι ⊆ ((↑) ⁻¹' V : Set D)ᶜ := by
    rintro _ ⟨n, rfl⟩ hdV
    exact (Set.mem_iInter.mp (hVU hdV) n) (Set.mem_singleton _)
  exact (Set.infinite_range_of_injective ι.injective) (hfin.subset hrange_sub)

end FortAndRealWitnesses
end
