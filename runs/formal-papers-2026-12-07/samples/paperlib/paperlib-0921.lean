public section

namespace Nat

theorem one_mem_zimmertSet_iff {d : ℕ} : 1 ∈ zimmertSet d ↔ 7 ≤ d := by
  constructor
  · intro h
    have := h.2.1
    omega
  · intro hd
    refine ⟨le_rfl, by omega, by decide, ?_, fun _ ↦ odd_one⟩
    intro p hp _ hp1
    exact (hp.out.not_dvd_one hp1).elim

end Nat
end
