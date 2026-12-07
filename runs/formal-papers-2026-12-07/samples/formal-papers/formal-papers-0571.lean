public section

namespace Papers.arxiv_2412_09852

open PaperLib.CondorcetDomain

section ConcreteJoin3To4

theorem isRightObstruction_domainAlt3_iff {L : List PermTuple3} (hC : isCondorcet3Bool L = true)
    (a b c : Fin 3) :
    IsRightObstruction (domainAlt3 L) ((altEquivFin 3).symm a) ((altEquivFin 3).symm b)
      ((altEquivFin 3).symm c) ↔ isRightObstruction3Bool L a b c = true := by
  rw [domainAlt3, isRightObstruction_image_map_apply_iff, isRightObstruction3Bool_iff hC]

end ConcreteJoin3To4
end Papers.arxiv_2412_09852
end
