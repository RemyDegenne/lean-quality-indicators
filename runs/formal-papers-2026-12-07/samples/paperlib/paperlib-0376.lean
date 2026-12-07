public section

noncomputable section

open Filter Set Topology

open scoped ENNReal NNReal

namespace PaperLib.MusielakOrliczSeq

section HolderAndDuality

variable {ι 𝕜 : Type*} [RCLike 𝕜]

theorem summable_norm_mul {Φ : ι → OrliczFun} (hΦ : ∀ m, (Φ m).IsNice)
    (p : LargeModularSeq Φ 𝕜) (q : LargeModularSeq (conjugateFamily Φ hΦ) 𝕜) :
    Summable fun m ↦ ‖q m * p m‖ := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  by_cases hq0 : q = 0
  · subst hq0; simp
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.2 hp0
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.2 hq0
  refine ((summable_and_tsum_le_two_of_ne_zero hΦ hp0 hq0).1.mul_left (‖p‖ * ‖q‖)).congr fun m ↦ ?_
  rw [norm_mul]; field_simp [hp_pos.ne', hq_pos.ne']

end HolderAndDuality
end PaperLib.MusielakOrliczSeq
end
end
