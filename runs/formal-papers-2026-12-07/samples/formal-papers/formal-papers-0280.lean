public section

namespace Papers.arxiv_2505_06056

namespace MachinePool

theorem IsValid.size_pos {p : MachinePool} (hp : p.IsValid) : 1 ≤ p.size := by
  rcases hp with ⟨_, hle⟩
  rw [size_def]
  omega

end MachinePool
end Papers.arxiv_2505_06056
end
