public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

lemma linfNorm2_pos_iff {x : EuclideanSpace ℝ (Fin 2)} : 0 < linfNorm2 x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, linfNorm2_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨linfNorm2_nonneg x, h⟩⟩

end PaperLib.SimpleGraph
end
