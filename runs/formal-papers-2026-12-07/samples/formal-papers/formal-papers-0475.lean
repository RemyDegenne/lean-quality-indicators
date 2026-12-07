open scoped NNReal

namespace Papers.lipics_mfcs_2025_17

open Cslib Cslib.Logic.Kleene

public section

namespace TernaryTree

variable {ι β : Type*}

@[simp] theorem eval_map {γ : Type*} (f : β → γ) (t : TernaryTree ι β) (x : ι → Value) :
    (t.map f).eval x = f (t.eval x) := by
  induction t with
  | leaf => rfl
  | node i t₀ t₁ tᵤ ih₀ ih₁ ihᵤ =>
    cases h : x i <;> simp [map, h, ih₀, ih₁, ihᵤ]

end TernaryTree
end
end Papers.lipics_mfcs_2025_17
