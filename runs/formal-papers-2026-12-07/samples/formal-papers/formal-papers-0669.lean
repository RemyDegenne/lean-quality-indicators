@[expose] public section

namespace Papers.arxiv_2506_14062

open scoped BigOperators ENNReal

section LevelBridge

variable {fmt : FloatFormat} {ι : Type*} [Fintype ι]

@[simp, grind =]
lemma levelSlotWeight_realVal (weights : ι → Option (NormalizedWeight fmt)) (ℓ : ℤ) {n : ℕ}
    (ord : Fin n ≃ {j : ι // j ∈ levelActiveItems weights ℓ}) (k : Fin n) :
    (levelSlotWeight weights ℓ ord k).realVal = itemRealWeight (weights (ord k).1) := by
  obtain ⟨w, hw, _⟩ := (mem_levelActiveItems_iff weights ℓ (ord k).1).mp (ord k).2
  have hget : levelSlotWeight weights ℓ ord k = w := by
    dsimp [levelSlotWeight]
    simp [hw]
  rw [hget, hw, itemRealWeight_some]

end LevelBridge
end Papers.arxiv_2506_14062
end
