@[expose] public section

namespace Papers.arxiv_2303_04565

universe u w

theorem prLuk2Valid_iff_not_satisfiable_sim_tri {V : Type u} (α : PrLuk2Form V) :
    PrLuk2Valid α ↔ ¬ PrLuk2Satisfiable (.sim (.tri α)) := by
  rw [prLuk2Valid_iff_forall_e1_eq_one]; simp only [PrLuk2Satisfiable, not_exists]
  refine ⟨fun h W _ M hs ↦ ?_, fun h W inst M ↦ by_contra fun hne ↦ h W inst M ?_⟩
  · rw [M.e1_sim, M.e1_tri, h W M, lukTri_one, lukSim_def] at hs; norm_num at hs
  · rw [M.e1_sim, M.e1_tri, lukTri_of_ne_one hne, lukSim_def]; norm_num

end Papers.arxiv_2303_04565
end
