@[expose] public section

open CategoryTheory

section EilenbergMacLane

universe u

@[simp, grind =] lemma emMapFun_id {A : Type u} [AddCommMonoid A] (k : ℕ) (x : Fin k → A) :
    emMapFun (𝟙 (SegalGammaOp.mk k)) x = x := by ext j; simp [emMapFun_def, Fin.succ_inj]

end EilenbergMacLane
end
