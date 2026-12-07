public section

namespace Papers.arxiv_2610_01197

open scoped Matrix

open Set

section CoreDefs

variable {n₁ n₂ m₁ m₂ : ℕ} (P : ILPQILP n₁ n₂ m₁ m₂)

lemma ILPQILP.mem_feasibleSet_iff {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    z ∈ P.feasibleSet ↔
      ∃ (x : Fin n₁ → ℤ) (y : Fin n₂ → ℤ),
        z = (Pi.intCastAddMonoidHom (Fin n₁) x, Pi.intCastAddMonoidHom (Fin n₂) y) ∧
          P.leaderConstr (Pi.intCastAddMonoidHom (Fin n₁) x, Pi.intCastAddMonoidHom (Fin n₂) y) ∧
          y ∈ P.followerOpt x := by
  rfl

end CoreDefs
end Papers.arxiv_2610_01197
end
