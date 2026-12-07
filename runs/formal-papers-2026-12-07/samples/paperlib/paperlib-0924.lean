public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section TokenJumpGraph

variable {V W : Type*}

@[simp]
theorem Iso.tokenJumpGraphIso_trans {U : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph U} (e₁ : G ≃g H) (e₂ : H ≃g K) (k : ℕ) :
    Iso.tokenJumpGraphIso (e₁.trans e₂) k =
      (Iso.tokenJumpGraphIso e₁ k).trans (Iso.tokenJumpGraphIso e₂ k) := by
  refine RelIso.ext fun I ↦ Subtype.ext ?_
  ext x
  simp only [Iso.tokenJumpGraphIso_apply_val, RelIso.trans_apply, Finset.mem_map,
    RelIso.coe_fn_toEquiv, Equiv.toEmbedding_apply]
  exact ⟨fun ⟨a, ha, hEq⟩ ↦ ⟨e₁ a, ⟨a, ha, rfl⟩, hEq⟩,
    fun ⟨_, ⟨a, ha, rfl⟩, hEq⟩ ↦ ⟨a, ha, hEq⟩⟩

end TokenJumpGraph
end PaperLib.SimpleGraph
end
