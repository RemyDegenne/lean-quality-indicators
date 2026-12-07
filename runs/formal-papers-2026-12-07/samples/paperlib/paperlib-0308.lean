@[expose] public section

section PointedExtensions

variable {α : Type*} [Preorder α]

@[simp, grind =] lemma LowerSet.withBotOrderIso_insert_bot_image (I : LowerSet α)
    (hI : IsLowerSet (insert ⊥ (WithBot.some '' (I : Set α)))) :
    LowerSet.withBotOrderIso ⟨insert ⊥ (WithBot.some '' (I : Set α)), hI⟩ = I :=
  ((LowerSet.withBotOrderIso (α := α)).symm_apply_eq.mp (LowerSet.ext (by simp))).symm

end PointedExtensions
end
