@[expose] public section

open Filter Finset

namespace PisotExpansion

section EventuallyPeriodic

theorem hasTailPeriod_iff_pos_and_minimalTailPeriod_dvd {α : Type*} {f : ℕ → α}
    (hf : IsEventuallyPeriodic f) (P : ℕ) :
    HasTailPeriod f P ↔ 0 < P ∧ minimalTailPeriod f ∣ P := by
  refine ⟨fun h ↦ ⟨h.1, minimalTailPeriod_dvd h⟩, fun ⟨hP, hdvd⟩ ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hdvd; obtain ⟨_, N, hN⟩ := hasTailPeriod_minimalTailPeriod hf
  exact ⟨hP, N, fun n hn ↦ by simpa [mul_comm] using add_mul_eq_of_tail_period hN k n hn⟩

end EventuallyPeriodic
end PisotExpansion
end
