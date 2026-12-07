@[expose] public section

namespace Papers.arxiv_2205_05618

open Filter Set

section Controls

namespace InterventionControls

theorem strictDominates_def (v u : InterventionControls) :
    v.StrictDominates u = (v.Dominates u ∧ v ≠ u) := rfl

end InterventionControls
end Controls
end Papers.arxiv_2205_05618
end
