public section

namespace PaperLib.ProbabilityTheory

open Filter Set

open _root_.ProbabilityTheory

open scoped Topology

lemma incFinset_def (l n : ℕ) :
    incFinset l n = (boxFinset l n).filter StrictMono := rfl

end PaperLib.ProbabilityTheory
end
