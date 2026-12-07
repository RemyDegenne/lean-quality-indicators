@[expose] public section

section LivingstoneWagnerTheorem

open Finset

open scoped Pointwise

namespace Set.powersetCard

variable {G α : Type*} [Group G] [MulAction G α] [DecidableEq α]

theorem upOp_liftOrbitFun_smul {k : ℕ}
    (φ : MulAction.orbitRel.Quotient G (Set.powersetCard α k) → ℚ) (g : G)
    (B : Set.powersetCard α (k + 1)) :
    upOp (liftOrbitFun k φ) (g • B).1 = upOp (liftOrbitFun k φ) B.1 := by
  rw [Set.powersetCard.coe_smul]
  simp_rw [upOp_apply]
  refine sum_bij (fun y _ ↦ g⁻¹ • y) ?_ ?_ ?_ ?_
  · intro y hy; rcases mem_smul_finset.mp hy with ⟨x, hx, rfl⟩; simpa only [inv_smul_smul] using hx
  · intro y₁ _ y₂ _ h; exact (MulAction.injective g⁻¹) h
  · intro x hx; exact ⟨g • x, mem_smul_finset.mpr ⟨x, hx, rfl⟩, inv_smul_smul g x⟩
  · intro y hy
    rcases mem_smul_finset.mp hy with ⟨x, hx, rfl⟩
    rw [inv_smul_smul]
    have herase : (g • B.1).erase (g • x) = g • (B.1.erase x) := by
      ext z; simp only [mem_erase, mem_smul_finset, ne_eq]
      constructor
      · rintro ⟨hne, a, ha, rfl⟩
        exact ⟨a, ⟨fun hax ↦ hne (congrArg _ hax), ha⟩, rfl⟩
      · rintro ⟨a, ⟨hne, ha⟩, rfl⟩
        exact ⟨fun h ↦ hne ((MulAction.injective g) h), a, ha, rfl⟩
    rw [herase, liftOrbitFun_smul]

end Set.powersetCard
end LivingstoneWagnerTheorem
end
