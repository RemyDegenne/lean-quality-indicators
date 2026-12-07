public section

noncomputable section

open Bornology Filter Set TopologicalSpace

open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2201_00580

open TauCeti PaperLib.Optimization.FirstOrder

theorem existsUnique_isMinOn_costJEps_admissibleSet {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (Y₀ : HEn hl) (YTd : L2Space l) {ε : ℝ} (hε : 0 < ε)
    {Fmin Fmax Gmin Gmax : ℝ} (hF : Fmin ≤ Fmax) (hG : Gmin ≤ Gmax) :
    ∃! Wstar : L2TSpace T l, Wstar ∈ admissibleSet T l Fmin Fmax Gmin Gmax ∧
      IsMinOn (costJEps T hl Y₀ YTd ε) (admissibleSet T l Fmin Fmax Gmin Gmax) Wstar :=
  existsUnique_isMinOn_costJEps hT hl Y₀ YTd hε
    (nonempty_admissibleSet hF hG)
    (isClosed_admissibleSet T l Fmin Fmax Gmin Gmax)
    (convex_admissibleSet T l Fmin Fmax Gmin Gmax)

end Papers.arxiv_2201_00580
end
end
