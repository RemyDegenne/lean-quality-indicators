public section

namespace NAryOp

variable {R : Type*} {n : ℕ}

lemma isScalarId_def (g : (Fin n → R) → R) (e : R) :
    IsScalarId g e = ∀ (i : Fin n) (x : R), g (Function.update (fun _ ↦ e) i x) = x := by rfl

end NAryOp
end
