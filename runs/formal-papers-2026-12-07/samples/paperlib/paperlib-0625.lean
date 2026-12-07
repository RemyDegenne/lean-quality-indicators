public section

namespace PaperLib.PCenter

section Witnesses

theorem isPCenterOptimal_witnessDist2_subset_singleton_one :
    IsPCenterOptimal witnessDist2 ({1} : Finset (Fin 2)) 1 ({1} : Finset (Fin 2)) := by
  rw [isPCenterOptimal_iff]
  refine ⟨singleton_one_feasible_fin2, fun S' hS' ↦ ?_⟩
  rcases feasible_one_eq_singleton_fin2 hS' with rfl | rfl
  · rw [pCenterRadius_eq_coe_pCenterVal witnessDist2 (Finset.singleton_nonempty 1)
          (Finset.singleton_nonempty 1),
        pCenterRadius_eq_coe_pCenterVal witnessDist2 (Finset.singleton_nonempty 1)
          (Finset.singleton_nonempty 0)]
    refine WithTop.coe_le_coe.mpr (le_trans (b := 1) ?_ ?_)
    · rw [pCenterVal_le_iff]
      intro i hi
      rw [Finset.mem_singleton.mp hi]
      exact ⟨1, Finset.mem_singleton_self 1, by simp [witnessDist2_apply]⟩
    · exact le_pCenterVal_of_forall witnessDist2 (Finset.singleton_nonempty 1)
        (Finset.singleton_nonempty 0) (Finset.mem_singleton_self 1)
        (fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; simp [witnessDist2_apply])
  · exact le_rfl

end Witnesses
end PaperLib.PCenter
end
