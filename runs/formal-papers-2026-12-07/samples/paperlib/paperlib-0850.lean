@[expose] public section

open scoped Matrix

namespace QuantumInformation

section MajoranaCombinatorics

@[simp] theorem majoranaParity_empty {m : ℕ} :
    majoranaParity (∅ : Finset (Fin (2 * m))) = 0 := by
  simp [majoranaParity_def]

end MajoranaCombinatorics
end QuantumInformation
end
