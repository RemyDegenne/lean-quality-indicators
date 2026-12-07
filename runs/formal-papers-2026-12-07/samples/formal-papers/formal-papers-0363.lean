public section

namespace Papers.arxiv_2502_00841

open Finset

theorem isOptimalMax_iff {n : ℕ} {α : Type*} [LE α]
    {f : Equiv.Perm (Fin n) → α} {σ : Equiv.Perm (Fin n)} :
    IsOptimalMax f σ ↔ ∀ τ : Equiv.Perm (Fin n), f τ ≤ f σ := by
  rfl

end Papers.arxiv_2502_00841
end
