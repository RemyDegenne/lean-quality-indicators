@[expose] public section

noncomputable section

namespace Papers.arxiv_2507_22578

namespace EulerVorticity

open Filter Set

open scoped ContDiff Topology

theorem symPhi4_def (ξ : Jet1) :
    symPhi4 ξ = -ξ 0 * ξ 1 * ξ 5 + ξ 0 * ξ 2 * ξ 6 + ξ 1 * ξ 2 := rfl

end EulerVorticity
end Papers.arxiv_2507_22578
end
end
