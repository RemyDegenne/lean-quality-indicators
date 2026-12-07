@[expose] public section

namespace CombPolytope

section McMullenCore

theorem IsMcMullenFVector.g_one_le_interior {d : ℕ} {f : ℕ → ℤ} (h : IsMcMullenFVector d f)
    {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ d - 1) : mcmullenG d f 1 ≤ mcmullenG d f i := by
  by_cases hhalf : i ≤ d / 2
  · exact h.g_one_le h1 hhalf
  · rw [h.symm_all (by omega : i ≤ d)]
    exact h.g_one_le (by omega) (by omega)

end McMullenCore
end CombPolytope
end
