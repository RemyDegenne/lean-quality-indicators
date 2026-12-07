public section

open Bornology Filter Metric Set Topology

open _root_.MeasureTheory PaperLib.MeasureTheory

namespace PaperLib.VariationalAnalysis

section ValueDefinitions

variable {α : Type*}

@[grind =]
lemma supFg_apply (f g : α → ℝ) (s : ℝ) :
    supFg f g s = sSup ((fun x ↦ (f x : EReal)) '' {x : α | g x ≤ s}) :=
  _root_.MeasureTheory.erealCorrespondenceSup_eq_sSup_image _ _ s

end ValueDefinitions
end PaperLib.VariationalAnalysis
end
