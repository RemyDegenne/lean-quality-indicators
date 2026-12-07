public section

namespace PaperLib.Finset

open _root_.Finset

theorem isRangeAddDirectSum_singleton_zero_left (n : ℕ) :
    IsRangeAddDirectSum n {0} (range n) := by
  refine ⟨fun x hx ↦ ?_, fun a ha b hb ↦ ?_⟩
  · refine ⟨(0, x), ⟨mem_product.mpr ⟨mem_singleton_self 0, mem_range.mpr hx⟩, Nat.zero_add x⟩,
      fun ⟨a, b⟩ ⟨hab, hsum⟩ ↦ ?_⟩
    rw [mem_product, mem_singleton] at hab
    rcases hab with ⟨rfl, _⟩
    simp only [Nat.zero_add] at hsum
    subst hsum
    rfl
  · rw [mem_singleton] at ha
    rw [mem_range] at hb
    omega

end PaperLib.Finset
end
