namespace Papers.arxiv_2411_06924

public section

open Cslib.GameTheory.FairDivision.Indivisible

open Turing.MultiTapeTM

theorem HalfIntInstance.toRaw_isHeavyAt {n m : ℕ} (I : HalfIntInstance n m)
    (a : Fin n) (g : Fin m) :
    I.toRaw.isHeavyAt a.1 g.1 = I.isHeavy a g := by
  dsimp only [RawHalfIntInstance.isHeavyAt, HalfIntInstance.toRaw]
  have hg : g.1 < ((List.finRange m).map fun g =>
      (List.finRange n).map fun a => I.isHeavy a g).length := by simp [g.2]
  rw [List.getD_eq_getElem _ _ hg, List.getElem_map, List.getElem_finRange]
  simp only [Fin.cast_mk, Fin.eta]
  have ha : a.1 < ((List.finRange n).map fun a => I.isHeavy a g).length := by simp [a.2]
  rw [List.getD_eq_getElem _ _ ha, List.getElem_map, List.getElem_finRange]
  simp

end
end Papers.arxiv_2411_06924
