@[expose] public noncomputable section

universe u

namespace SetTheory.Game

@[simp, grind =] theorem ofLists_zero_nil : Game.ofLists ([0] : List Game.{u}) [] = 1 :=
  (mk_eq_ofLists (x := 1) (by simp) (fun _ hg ↦ ⟨default, (List.mem_singleton.mp hg).symm⟩)
    isEmptyElim (by simp)).symm

end SetTheory.Game
end
