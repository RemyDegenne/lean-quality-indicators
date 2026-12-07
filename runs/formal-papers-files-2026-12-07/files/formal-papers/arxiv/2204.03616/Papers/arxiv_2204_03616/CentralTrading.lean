module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaotong Guo, Ao Qu, Hongmou Zhang, Peyman
   Noursalehi, Jinhua Zhao, "Dissolving the Segmentation of a Shared Mobility Market: A
   Framework and Four Market Structure Designs", arXiv:2204.03616 (arXiv:2204.03616v3),
   https://arxiv.org/abs/2204.03616v3, DOI: https://doi.org/10.1016/j.trc.2023.104397. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03616.RTVOptimization

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Central Information-Trading Market Mechanism and Proportional Fee Splitting

This module formalizes the central trading market mechanism for multi-platform shared mobility
systems on top of the request-trip-vehicle (RTV) optimization framework under standard Lean axioms.

Starting from an initial segmented multi-platform assignment `m₀`, unsatisfied customer requests
and unmatched vehicles decompose into pairwise-disjoint per-platform residual pools. A central
broker solves a residual RTV matching problem between unsatisfied requests and unmatched vehicles
across all platforms, augmenting `m₀` into a globally feasible assignment and splitting information
fees proportionally across request-selling platforms on multi-platform shared rides.

## Main declarations

* `Papers.arxiv_2204_03616.platformUnsatisfiedRequests`,
  `Papers.arxiv_2204_03616.platformUnmatchedVehicles`,
  `Papers.arxiv_2204_03616.biUnion_platformUnsatisfiedRequests`,
  `Papers.arxiv_2204_03616.biUnion_platformUnmatchedVehicles`,
  `Papers.arxiv_2204_03616.sum_card_platformUnsatisfiedRequests`,
  `Papers.arxiv_2204_03616.sum_card_platformUnmatchedVehicles`.
* `Papers.arxiv_2204_03616.centralResidualSubgraph`,
  `Papers.arxiv_2204_03616.centralResidualSubgraph_le_singlePlatformSubgraph`,
  `Papers.arxiv_2204_03616.isFeasibleAssignment_centralAugment`,
  `Papers.arxiv_2204_03616.card_unsatisfiedRequests_centralAugment`,
  `Papers.arxiv_2204_03616.maxCentralResidualProfit`,
  `Papers.arxiv_2204_03616.exists_optimal_centralResidualTrade`.
* `Papers.arxiv_2204_03616.sharedTradeFeeSeller1`,
  `Papers.arxiv_2204_03616.sharedTradeFeeSeller2`,
  `Papers.arxiv_2204_03616.tripTradeFee`,
  `Papers.arxiv_2204_03616.sharedTradeFeeSeller1_add_sharedTradeFeeSeller2`,
  `Papers.arxiv_2204_03616.sharedTrade_mutual_profit_gain`,
  `Papers.arxiv_2204_03616.sum_tripTradeFee`.

## Source correspondence

`main.tex` (Guo, Qu, Zhang, Noursalehi, and Zhao,
`arXiv:2204.03616v3`): Sections 3.6 & 3.9, Section 4.3 (Central Trading Market Mechanism), and
Sections 5.2.1
& 5.2.4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_03616

/-! ### 1. Per-platform residual unsatisfied requests and unmatched vehicles -/

/-- Unsatisfied customer requests belonging to platform `p` after an initial assignment `m₀`. -/
noncomputable def platformUnsatisfiedRequests {Req Veh Plat : Type*} [Fintype Req]
    (reqPlat : Req → Plat) (m₀ : Finset (Finset Req × Veh)) (p : Plat) : Finset Req := by
  classical exact (unsatisfiedRequests m₀).filter fun r ↦ reqPlat r = p

/-- Available vehicles belonging to platform `p` left unmatched by an initial assignment `m₀`. -/
noncomputable def platformUnmatchedVehicles {Req Veh Plat : Type*} [Fintype Veh]
    (vehPlat : Veh → Plat) (m₀ : Finset (Finset Req × Veh)) (p : Plat) : Finset Veh := by
  classical exact (unmatchedVehicles m₀).filter fun v ↦ vehPlat v = p

section ResidualPartitionAPI
variable {Req Veh Plat : Type*}

@[simp, grind =] theorem mem_platformUnsatisfiedRequests_iff [Fintype Req]
    {reqPlat : Req → Plat} {m₀ : Finset (Finset Req × Veh)} {p : Plat} {r : Req} :
    r ∈ platformUnsatisfiedRequests reqPlat m₀ p ↔
      r ∈ unsatisfiedRequests m₀ ∧ reqPlat r = p := by
  classical simp [platformUnsatisfiedRequests]

theorem platformUnsatisfiedRequests_def [Fintype Req] [DecidableEq Plat]
    (reqPlat : Req → Plat) (m₀ : Finset (Finset Req × Veh)) (p : Plat) :
    platformUnsatisfiedRequests reqPlat m₀ p =
      (unsatisfiedRequests m₀).filter fun r ↦ reqPlat r = p := by
  ext r; simp

/-- Every per-platform unsatisfied request set is contained in `unsatisfiedRequests m₀`. -/
theorem platformUnsatisfiedRequests_subset [Fintype Req]
    (reqPlat : Req → Plat) (m₀ : Finset (Finset Req × Veh)) (p : Plat) :
    platformUnsatisfiedRequests reqPlat m₀ p ⊆ unsatisfiedRequests m₀ :=
  fun _ hr ↦ (mem_platformUnsatisfiedRequests_iff.mp hr).1

/-- Per-platform unsatisfied request pools for distinct platforms are disjoint. -/
theorem disjoint_platformUnsatisfiedRequests [Fintype Req]
    (reqPlat : Req → Plat) (m₀ : Finset (Finset Req × Veh)) {p₁ p₂ : Plat} (hne : p₁ ≠ p₂) :
    Disjoint (platformUnsatisfiedRequests reqPlat m₀ p₁)
      (platformUnsatisfiedRequests reqPlat m₀ p₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_platformUnsatisfiedRequests_iff.mp h₁).2.symm.trans
      (mem_platformUnsatisfiedRequests_iff.mp h₂).2)

/-- The family `platformUnsatisfiedRequests reqPlat m₀` is pairwise disjoint across platforms. -/
theorem pairwiseDisjoint_platformUnsatisfiedRequests [Fintype Req]
    (reqPlat : Req → Plat) (m₀ : Finset (Finset Req × Veh)) :
    (Set.univ : Set Plat).PairwiseDisjoint (platformUnsatisfiedRequests reqPlat m₀) :=
  fun _ _ _ _ hne ↦ disjoint_platformUnsatisfiedRequests reqPlat m₀ hne

/-- Across finitely many platforms, the union of per-platform unsatisfied request pools equals
`unsatisfiedRequests m₀`. -/
@[simp] theorem biUnion_platformUnsatisfiedRequests [Fintype Req] [DecidableEq Req] [Fintype Plat]
    (reqPlat : Req → Plat) (m₀ : Finset (Finset Req × Veh)) :
    Finset.univ.biUnion (platformUnsatisfiedRequests reqPlat m₀) = unsatisfiedRequests m₀ := by
  ext r
  simp only [Finset.mem_biUnion, Finset.mem_univ, mem_platformUnsatisfiedRequests_iff, true_and]
  exact ⟨fun ⟨_, hr, _⟩ ↦ hr, fun hr ↦ ⟨reqPlat r, hr, rfl⟩⟩

/-- Total unsatisfied request count equals the sum of per-platform unsatisfied request counts. -/
theorem sum_card_platformUnsatisfiedRequests [Fintype Req] [Fintype Plat]
    (reqPlat : Req → Plat) (m₀ : Finset (Finset Req × Veh)) :
    ∑ p : Plat, (platformUnsatisfiedRequests reqPlat m₀ p).card =
      (unsatisfiedRequests m₀).card := by
  classical
  rw [← Finset.card_biUnion (fun _ _ _ _ hne ↦
    disjoint_platformUnsatisfiedRequests reqPlat m₀ hne), biUnion_platformUnsatisfiedRequests]

@[simp, grind =] theorem mem_platformUnmatchedVehicles_iff [Fintype Veh]
    {vehPlat : Veh → Plat} {m₀ : Finset (Finset Req × Veh)} {p : Plat} {v : Veh} :
    v ∈ platformUnmatchedVehicles vehPlat m₀ p ↔
      v ∈ unmatchedVehicles m₀ ∧ vehPlat v = p := by
  classical simp [platformUnmatchedVehicles]

theorem platformUnmatchedVehicles_def [Fintype Veh] [DecidableEq Plat]
    (vehPlat : Veh → Plat) (m₀ : Finset (Finset Req × Veh)) (p : Plat) :
    platformUnmatchedVehicles vehPlat m₀ p =
      (unmatchedVehicles m₀).filter fun v ↦ vehPlat v = p := by
  ext v; simp

/-- Every per-platform unmatched vehicle set is contained in `unmatchedVehicles m₀`. -/
theorem platformUnmatchedVehicles_subset [Fintype Veh]
    (vehPlat : Veh → Plat) (m₀ : Finset (Finset Req × Veh)) (p : Plat) :
    platformUnmatchedVehicles vehPlat m₀ p ⊆ unmatchedVehicles m₀ :=
  fun _ hv ↦ (mem_platformUnmatchedVehicles_iff.mp hv).1

/-- Per-platform unmatched vehicle pools for distinct platforms are disjoint. -/
theorem disjoint_platformUnmatchedVehicles [Fintype Veh]
    (vehPlat : Veh → Plat) (m₀ : Finset (Finset Req × Veh)) {p₁ p₂ : Plat} (hne : p₁ ≠ p₂) :
    Disjoint (platformUnmatchedVehicles vehPlat m₀ p₁)
      (platformUnmatchedVehicles vehPlat m₀ p₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_platformUnmatchedVehicles_iff.mp h₁).2.symm.trans
      (mem_platformUnmatchedVehicles_iff.mp h₂).2)

/-- The family `platformUnmatchedVehicles vehPlat m₀` is pairwise disjoint across platforms. -/
theorem pairwiseDisjoint_platformUnmatchedVehicles [Fintype Veh]
    (vehPlat : Veh → Plat) (m₀ : Finset (Finset Req × Veh)) :
    (Set.univ : Set Plat).PairwiseDisjoint (platformUnmatchedVehicles vehPlat m₀) :=
  fun _ _ _ _ hne ↦ disjoint_platformUnmatchedVehicles vehPlat m₀ hne

/-- Across finitely many platforms, the union of per-platform unmatched vehicle pools equals
`unmatchedVehicles m₀`. -/
@[simp] theorem biUnion_platformUnmatchedVehicles [Fintype Veh] [DecidableEq Veh] [Fintype Plat]
    (vehPlat : Veh → Plat) (m₀ : Finset (Finset Req × Veh)) :
    Finset.univ.biUnion (platformUnmatchedVehicles vehPlat m₀) = unmatchedVehicles m₀ := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, mem_platformUnmatchedVehicles_iff, true_and]
  exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨vehPlat v, hv, rfl⟩⟩

/-- Total unmatched vehicle count equals the sum of per-platform unmatched vehicle counts. -/
theorem sum_card_platformUnmatchedVehicles [Fintype Veh] [Fintype Plat]
    (vehPlat : Veh → Plat) (m₀ : Finset (Finset Req × Veh)) :
    ∑ p : Plat, (platformUnmatchedVehicles vehPlat m₀ p).card =
      (unmatchedVehicles m₀).card := by
  classical
  rw [← Finset.card_biUnion (fun _ _ _ _ hne ↦
    disjoint_platformUnmatchedVehicles vehPlat m₀ hne), biUnion_platformUnmatchedVehicles]

end ResidualPartitionAPI

/-! ### 2. Central trading market mechanism and residual RTV augmentation -/

/-- Customer requests served by `m₁ ∪ m₂` equal the union of requests served by `m₁` and `m₂`. -/
@[simp] theorem servedRequests_union {Req Veh : Type*} [DecidableEq Req] [DecidableEq Veh]
    (m₁ m₂ : Finset (Finset Req × Veh)) :
    servedRequests (m₁ ∪ m₂) = servedRequests m₁ ∪ servedRequests m₂ := by
  ext r
  simp only [mem_servedRequests_iff, Finset.mem_union]
  exact ⟨fun ⟨p, hp, hr⟩ ↦ hp.elim (fun h₁ ↦ Or.inl ⟨p, h₁, hr⟩) (fun h₂ ↦ Or.inr ⟨p, h₂, hr⟩),
    fun h ↦ h.elim (fun ⟨p, h₁, hr⟩ ↦ ⟨p, Or.inl h₁, hr⟩)
      (fun ⟨p, h₂, hr⟩ ↦ ⟨p, Or.inr h₂, hr⟩)⟩

/-- Unsatisfied requests after augmenting `m₀` by `m_trade` equal `unsatisfiedRequests m₀` with
`servedRequests m_trade` removed. -/
@[simp] theorem unsatisfiedRequests_union {Req Veh : Type*} [Fintype Req] [DecidableEq Req]
    [DecidableEq Veh] (m₀ m_trade : Finset (Finset Req × Veh)) :
    unsatisfiedRequests (m₀ ∪ m_trade) = unsatisfiedRequests m₀ \ servedRequests m_trade := by
  ext r
  simp only [mem_unsatisfiedRequests_iff, Finset.mem_union, Finset.mem_sdiff,
    mem_servedRequests_iff, not_exists, not_and]
  exact ⟨fun h ↦ ⟨fun p hp ↦ h p (Or.inl hp), fun p hp ↦ h p (Or.inr hp)⟩,
    fun ⟨h₁, h₂⟩ p hp ↦ hp.elim (h₁ p) (h₂ p)⟩

/-- Augmenting an assignment never increases the number of unsatisfied customer requests. -/
theorem card_unsatisfiedRequests_centralAugment_le {Req Veh : Type*} [Fintype Req]
    [DecidableEq Req] [DecidableEq Veh] (m₀ m_trade : Finset (Finset Req × Veh)) :
    (unsatisfiedRequests (m₀ ∪ m_trade)).card ≤ (unsatisfiedRequests m₀).card := by
  rw [unsatisfiedRequests_union]
  exact Finset.card_le_card Finset.sdiff_subset

/-- Central residual RTV subgraph on the unsatisfied requests `unsatisfiedRequests m₀`, unmatched
vehicles `unmatchedVehicles m₀`, and candidate trips `T ∈ TSet` formed solely from unsatisfied
requests after an initial assignment `m₀`. -/
noncomputable def centralResidualSubgraph {Req Veh : Type*} [Fintype Req] [Fintype Veh]
    (TSet : Set (Finset Req)) (feasTV : Finset Req → Veh → Prop)
    (m₀ : Finset (Finset Req × Veh)) : (rtvGraph TSet feasTV).Subgraph where
  verts := {x | match x with
    | .req r => r ∈ unsatisfiedRequests m₀
    | .veh v => v ∈ unmatchedVehicles m₀
    | .trip T => T ∈ TSet ∧ ∀ r ∈ T, r ∈ unsatisfiedRequests m₀}
  Adj u w := match u, w with
    | .req r, .trip T | .trip T, .req r =>
      T ∈ TSet ∧ r ∈ T ∧ ∀ r' ∈ T, r' ∈ unsatisfiedRequests m₀
    | .trip T, .veh v | .veh v, .trip T =>
      T ∈ TSet ∧ feasTV T v ∧ (∀ r' ∈ T, r' ∈ unsatisfiedRequests m₀) ∧
        v ∈ unmatchedVehicles m₀
    | _, _ => False
  adj_sub := by
    rintro (_ | _ | _) (_ | _ | _) h <;> first
      | exact h.elim | exact rtvGraph_adj_req_trip.mpr ⟨h.1, h.2.1⟩
      | exact rtvGraph_adj_trip_req.mpr ⟨h.1, h.2.1⟩
      | exact rtvGraph_adj_trip_veh.mpr ⟨h.1, h.2.1⟩
      | exact rtvGraph_adj_veh_trip.mpr ⟨h.1, h.2.1⟩
  edge_vert := by
    rintro (_ | _ | _) (_ | _ | _) h <;> first
      | exact h.elim | exact h.2.2 _ h.2.1 | exact ⟨h.1, h.2.2⟩
      | exact ⟨h.1, h.2.2.1⟩ | exact h.2.2.2
  symm := ⟨by intro u w h; cases u <;> cases w <;> exact h⟩

section CentralResidualAPI
variable {Req Veh Plat : Type*} [Fintype Req] [Fintype Veh]
  {TSet : Set (Finset Req)} {feasTV : Finset Req → Veh → Prop}

@[simp, grind =] theorem req_mem_centralResidualSubgraph_verts
    {m₀ : Finset (Finset Req × Veh)} {r : Req} :
    RTVVertex.req r ∈ (centralResidualSubgraph TSet feasTV m₀).verts ↔
      r ∈ unsatisfiedRequests m₀ := Iff.rfl

@[simp, grind =] theorem veh_mem_centralResidualSubgraph_verts
    {m₀ : Finset (Finset Req × Veh)} {v : Veh} :
    RTVVertex.veh v ∈ (centralResidualSubgraph TSet feasTV m₀).verts ↔
      v ∈ unmatchedVehicles m₀ := Iff.rfl

@[simp, grind =] theorem trip_mem_centralResidualSubgraph_verts
    {m₀ : Finset (Finset Req × Veh)} {T : Finset Req} :
    RTVVertex.trip T ∈ (centralResidualSubgraph TSet feasTV m₀).verts ↔
      T ∈ TSet ∧ ∀ r ∈ T, r ∈ unsatisfiedRequests m₀ := Iff.rfl

@[simp, grind =] theorem centralResidualSubgraph_adj_req_trip
    {m₀ : Finset (Finset Req × Veh)} {r : Req} {T : Finset Req} :
    (centralResidualSubgraph TSet feasTV m₀).Adj (.req r) (.trip T) ↔
      T ∈ TSet ∧ r ∈ T ∧ ∀ r' ∈ T, r' ∈ unsatisfiedRequests m₀ := Iff.rfl

@[simp, grind =] theorem centralResidualSubgraph_adj_trip_req
    {m₀ : Finset (Finset Req × Veh)} {T : Finset Req} {r : Req} :
    (centralResidualSubgraph TSet feasTV m₀).Adj (.trip T) (.req r) ↔
      T ∈ TSet ∧ r ∈ T ∧ ∀ r' ∈ T, r' ∈ unsatisfiedRequests m₀ := Iff.rfl

@[simp, grind =] theorem centralResidualSubgraph_adj_trip_veh
    {m₀ : Finset (Finset Req × Veh)} {T : Finset Req} {v : Veh} :
    (centralResidualSubgraph TSet feasTV m₀).Adj (.trip T) (.veh v) ↔
      T ∈ TSet ∧ feasTV T v ∧ (∀ r' ∈ T, r' ∈ unsatisfiedRequests m₀) ∧
        v ∈ unmatchedVehicles m₀ := Iff.rfl

@[simp, grind =] theorem centralResidualSubgraph_adj_veh_trip
    {m₀ : Finset (Finset Req × Veh)} {v : Veh} {T : Finset Req} :
    (centralResidualSubgraph TSet feasTV m₀).Adj (.veh v) (.trip T) ↔
      T ∈ TSet ∧ feasTV T v ∧ (∀ r' ∈ T, r' ∈ unsatisfiedRequests m₀) ∧
        v ∈ unmatchedVehicles m₀ := Iff.rfl

/-- Every `centralResidualSubgraph` is a subgraph of `singlePlatformSubgraph`. -/
theorem centralResidualSubgraph_le_singlePlatformSubgraph (m₀ : Finset (Finset Req × Veh)) :
    centralResidualSubgraph TSet feasTV m₀ ≤ singlePlatformSubgraph TSet feasTV := by
  refine ⟨fun x hx ↦ ?_, fun _ _ ha ↦
    singlePlatformSubgraph_adj.mpr ((centralResidualSubgraph TSet feasTV m₀).adj_sub ha)⟩
  cases x with
  | req _ => exact req_mem_singlePlatformSubgraph_verts
  | veh _ => exact veh_mem_singlePlatformSubgraph_verts
  | trip _ => exact trip_mem_singlePlatformSubgraph_verts.mpr hx.1

/-- When the initial assignment is empty, `centralResidualSubgraph` coincides with
`singlePlatformSubgraph`. -/
@[simp] theorem centralResidualSubgraph_empty :
    centralResidualSubgraph TSet feasTV (∅ : Finset (Finset Req × Veh)) =
      singlePlatformSubgraph TSet feasTV := by
  refine le_antisymm (centralResidualSubgraph_le_singlePlatformSubgraph ∅) ⟨fun x hx ↦ ?_, ?_⟩
  · cases x with
    | req _ => simp
    | veh _ => simp
    | trip _ => simp [trip_mem_singlePlatformSubgraph_verts.mp hx]
  · intro u w ha
    cases u <;> cases w <;> first
      | exact (not_subgraph_rtvGraph_adj_req_req _ ha).elim
      | exact (not_subgraph_rtvGraph_adj_req_veh _ ha).elim
      | exact (not_subgraph_rtvGraph_adj_veh_req _ ha).elim
      | exact (not_subgraph_rtvGraph_adj_trip_trip _ ha).elim
      | exact (not_subgraph_rtvGraph_adj_veh_veh _ ha).elim
      | (rw [singlePlatformSubgraph_adj] at ha; simp_all)

private lemma centralResidual_veh_ne {m₀ m_trade : Finset (Finset Req × Veh)}
    (hm_trade : IsFeasibleAssignment (centralResidualSubgraph TSet feasTV m₀) m_trade) :
    ∀ p₁ ∈ m₀, ∀ p₂ ∈ m_trade, p₁.2 ≠ p₂.2 :=
  fun p₁ hp₁ _ hp₂ ↦
    mem_unmatchedVehicles_iff.mp
      (centralResidualSubgraph_adj_trip_veh.mp (hm_trade.adj_trip_veh hp₂)).2.2.2 p₁ hp₁

private lemma centralResidual_req_disjoint {m₀ m_trade : Finset (Finset Req × Veh)}
    (hm_trade : IsFeasibleAssignment (centralResidualSubgraph TSet feasTV m₀) m_trade) :
    ∀ p₁ ∈ m₀, ∀ p₂ ∈ m_trade, Disjoint p₁.1 p₂.1 :=
  fun p₁ hp₁ _ hp₂ ↦
    Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦
      mem_unsatisfiedRequests_iff.mp
        ((centralResidualSubgraph_adj_trip_veh.mp (hm_trade.adj_trip_veh hp₂)).2.2.1 r hr₂)
        p₁ hp₁ hr₁

/-- Any residual trade assignment `m_trade` feasible in `centralResidualSubgraph TSet feasTV m₀` is
disjoint as a set of trip-vehicle pairs from the initial assignment `m₀`. -/
theorem disjoint_of_isFeasibleAssignment_centralResidual {m₀ m_trade : Finset (Finset Req × Veh)}
    (hm_trade : IsFeasibleAssignment (centralResidualSubgraph TSet feasTV m₀) m_trade) :
    Disjoint m₀ m_trade :=
  disjoint_of_veh_ne (centralResidual_veh_ne hm_trade)

/-- Every customer request served by a residual trade assignment `m_trade` belongs to
`unsatisfiedRequests m₀`. -/
theorem servedRequests_subset_unsatisfiedRequests_of_centralResidual
    {m₀ m_trade : Finset (Finset Req × Veh)}
    (hm_trade : IsFeasibleAssignment (centralResidualSubgraph TSet feasTV m₀) m_trade) :
    servedRequests m_trade ⊆ unsatisfiedRequests m₀ := by
  intro r hr
  obtain ⟨p, hp, hrp⟩ := mem_servedRequests_iff.mp hr
  exact (centralResidualSubgraph_adj_trip_veh.mp (hm_trade.adj_trip_veh hp)).2.2.1 r hrp

/-- Requests served by `m₀` and requests served by any feasible residual trade assignment `m_trade`
are disjoint. -/
theorem disjoint_servedRequests_of_centralResidual {m₀ m_trade : Finset (Finset Req × Veh)}
    (hm_trade : IsFeasibleAssignment (centralResidualSubgraph TSet feasTV m₀) m_trade) :
    Disjoint (servedRequests m₀) (servedRequests m_trade) :=
  (disjoint_servedRequests_unsatisfiedRequests m₀).mono_right
    (servedRequests_subset_unsatisfiedRequests_of_centralResidual hm_trade)

/-- When no vehicles remain unmatched after `m₀`, the empty assignment is the unique feasible
assignment in `centralResidualSubgraph TSet feasTV m₀`. -/
@[simp] theorem isFeasibleAssignment_centralResidual_iff_eq_empty_of_unmatched_empty
    {m₀ m_trade : Finset (Finset Req × Veh)} (hun : unmatchedVehicles m₀ = ∅) :
    IsFeasibleAssignment (centralResidualSubgraph TSet feasTV m₀) m_trade ↔ m_trade = ∅ := by
  refine ⟨fun hm ↦ Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_,
    fun h ↦ h ▸ isFeasibleAssignment_empty _⟩
  have hv := (centralResidualSubgraph_adj_trip_veh.mp (hm.adj_trip_veh hp)).2.2.2
  rw [hun] at hv
  exact Finset.notMem_empty _ hv

/-- Disjoint-union central trading augmentation: combining any `singlePlatformSubgraph`-feasible
initial assignment `m₀` with any `centralResidualSubgraph`-feasible residual assignment `m_trade`
yields a globally feasible assignment in `singlePlatformSubgraph`. -/
theorem isFeasibleAssignment_centralAugment_disjUnion {m₀ m_trade : Finset (Finset Req × Veh)}
    (hm₀ : IsFeasibleAssignment (singlePlatformSubgraph TSet feasTV) m₀)
    (hm_trade : IsFeasibleAssignment (centralResidualSubgraph TSet feasTV m₀) m_trade) :
    IsFeasibleAssignment (singlePlatformSubgraph TSet feasTV)
      (m₀.disjUnion m_trade (disjoint_of_isFeasibleAssignment_centralResidual hm_trade)) :=
  hm₀.disjUnion hm_trade le_rfl (centralResidualSubgraph_le_singlePlatformSubgraph m₀)
    (centralResidual_veh_ne hm_trade) (centralResidual_req_disjoint hm_trade)

/-- Union central trading augmentation: for any `singlePlatformSubgraph`-feasible `m₀` and any
`centralResidualSubgraph`-feasible `m_trade`, `m₀ ∪ m_trade` is globally feasible in
`singlePlatformSubgraph`. -/
theorem isFeasibleAssignment_centralAugment [DecidableEq Req] [DecidableEq Veh]
    {m₀ m_trade : Finset (Finset Req × Veh)}
    (hm₀ : IsFeasibleAssignment (singlePlatformSubgraph TSet feasTV) m₀)
    (hm_trade : IsFeasibleAssignment (centralResidualSubgraph TSet feasTV m₀) m_trade) :
    IsFeasibleAssignment (singlePlatformSubgraph TSet feasTV) (m₀ ∪ m_trade) :=
  hm₀.union hm_trade le_rfl (centralResidualSubgraph_le_singlePlatformSubgraph m₀)
    (centralResidual_veh_ne hm_trade) (centralResidual_req_disjoint hm_trade)

/-- Specialization of `isFeasibleAssignment_centralAugment` to an initial segmented multi-platform
assignment `m₀`. -/
theorem isFeasibleAssignment_centralAugment_of_multiPlatform [DecidableEq Req] [DecidableEq Veh]
    {reqPlat : Req → Plat} {vehPlat : Veh → Plat} {m₀ m_trade : Finset (Finset Req × Veh)}
    (hm₀ : IsFeasibleAssignment (multiPlatformSubgraph TSet feasTV reqPlat vehPlat) m₀)
    (hm_trade : IsFeasibleAssignment (centralResidualSubgraph TSet feasTV m₀) m_trade) :
    IsFeasibleAssignment (singlePlatformSubgraph TSet feasTV) (m₀ ∪ m_trade) :=
  isFeasibleAssignment_centralAugment
    (hm₀.mono multiPlatformSubgraph_le_singlePlatformSubgraph) hm_trade

/-- Exact cardinality reduction of unsatisfied customer requests under central trading
augmentation. -/
theorem card_unsatisfiedRequests_centralAugment [DecidableEq Req] [DecidableEq Veh]
    {m₀ m_trade : Finset (Finset Req × Veh)}
    (hm_trade : IsFeasibleAssignment (centralResidualSubgraph TSet feasTV m₀) m_trade) :
    (unsatisfiedRequests (m₀ ∪ m_trade)).card =
      (unsatisfiedRequests m₀).card - (servedRequests m_trade).card := by
  have hsub := servedRequests_subset_unsatisfiedRequests_of_centralResidual hm_trade
  rw [unsatisfiedRequests_union, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]

/-- Whenever the residual trade assignment `m_trade` serves at least one request, central trading
augmentation strictly decreases the number of unsatisfied customer requests. -/
theorem card_unsatisfiedRequests_centralAugment_lt [DecidableEq Req] [DecidableEq Veh]
    {m₀ m_trade : Finset (Finset Req × Veh)}
    (hm_trade : IsFeasibleAssignment (centralResidualSubgraph TSet feasTV m₀) m_trade)
    (hne : (servedRequests m_trade).Nonempty) :
    (unsatisfiedRequests (m₀ ∪ m_trade)).card < (unsatisfiedRequests m₀).card := by
  have hle : (servedRequests m_trade).card ≤ (unsatisfiedRequests m₀).card :=
    Finset.card_le_card (servedRequests_subset_unsatisfiedRequests_of_centralResidual hm_trade)
  have hpos : 0 < (servedRequests m_trade).card := hne.card_pos
  rw [card_unsatisfiedRequests_centralAugment hm_trade]
  omega

/-- Additivity of `assignmentVMT` under central trading augmentation. -/
theorem assignmentVMT_centralAugment [DecidableEq Req] [DecidableEq Veh]
    (vmt : Finset Req → Veh → ℝ) {m₀ m_trade : Finset (Finset Req × Veh)}
    (hm_trade : IsFeasibleAssignment (centralResidualSubgraph TSet feasTV m₀) m_trade) :
    assignmentVMT vmt (m₀ ∪ m_trade) = assignmentVMT vmt m₀ + assignmentVMT vmt m_trade :=
  assignmentVMT_union vmt (disjoint_of_isFeasibleAssignment_centralResidual hm_trade)

/-- Additivity of total `assignmentProfit` under central trading augmentation. -/
theorem assignmentProfit_centralAugment [DecidableEq Req] [DecidableEq Veh]
    (tripProfit : Finset Req → Veh → ℝ) {m₀ m_trade : Finset (Finset Req × Veh)}
    (hm_trade : IsFeasibleAssignment (centralResidualSubgraph TSet feasTV m₀) m_trade) :
    assignmentProfit tripProfit (m₀ ∪ m_trade) =
      assignmentProfit tripProfit m₀ + assignmentProfit tripProfit m_trade :=
  assignmentProfit_union tripProfit (disjoint_of_isFeasibleAssignment_centralResidual hm_trade)

end CentralResidualAPI

/-- Maximum residual assignment profit achievable in the central trading market over all feasible
matchings on `centralResidualSubgraph TSet feasTV m₀`. -/
noncomputable def maxCentralResidualProfit {Req Veh : Type*} [Fintype Req] [Fintype Veh]
    (TSet : Set (Finset Req)) (feasTV : Finset Req → Veh → Prop)
    (m₀ : Finset (Finset Req × Veh)) (tripProfit : Finset Req → Veh → ℝ) : ℝ :=
  maxAssignmentProfit (centralResidualSubgraph TSet feasTV m₀) tripProfit

section CentralResidualOptimizationAPI
variable {Req Veh : Type*} [Fintype Req] [Fintype Veh]
  (TSet : Set (Finset Req)) (feasTV : Finset Req → Veh → Prop)
  (m₀ : Finset (Finset Req × Veh)) (tripProfit : Finset Req → Veh → ℝ)

theorem maxCentralResidualProfit_def :
    maxCentralResidualProfit TSet feasTV m₀ tripProfit =
      maxAssignmentProfit (centralResidualSubgraph TSet feasTV m₀) tripProfit := by
  unfold maxCentralResidualProfit; rfl

/-- Optimal central residual trading profit is always nonnegative. -/
theorem maxCentralResidualProfit_nonneg :
    0 ≤ maxCentralResidualProfit TSet feasTV m₀ tripProfit :=
  maxAssignmentProfit_nonneg (centralResidualSubgraph TSet feasTV m₀) tripProfit

/-- When no unmatched vehicles remain after `m₀`, optimal central residual trading profit is `0`. -/
theorem maxCentralResidualProfit_eq_zero_of_unmatched_empty
    (hun : unmatchedVehicles m₀ = ∅) :
    maxCentralResidualProfit TSet feasTV m₀ tripProfit = 0 := by
  rw [maxCentralResidualProfit_def]
  refine le_antisymm (maxAssignmentProfit_le_iff.mpr fun m hm ↦ ?_)
    (maxAssignmentProfit_nonneg _ _)
  rw [(isFeasibleAssignment_centralResidual_iff_eq_empty_of_unmatched_empty hun).mp hm,
    assignmentProfit_empty]

/-- Existence of an optimal central residual trade assignment `m_trade` maximizing residual profit
and combining with `m₀` into a globally feasible `singlePlatformSubgraph` assignment. -/
theorem exists_optimal_centralResidualTrade [DecidableEq Req] [DecidableEq Veh]
    (hm₀ : IsFeasibleAssignment (singlePlatformSubgraph TSet feasTV) m₀) :
    ∃ m_trade,
      IsFeasibleAssignment (centralResidualSubgraph TSet feasTV m₀) m_trade ∧
      assignmentProfit tripProfit m_trade =
        maxCentralResidualProfit TSet feasTV m₀ tripProfit ∧
      IsFeasibleAssignment (singlePlatformSubgraph TSet feasTV) (m₀ ∪ m_trade) ∧
      assignmentProfit tripProfit (m₀ ∪ m_trade) =
        assignmentProfit tripProfit m₀ +
          maxCentralResidualProfit TSet feasTV m₀ tripProfit := by
  obtain ⟨m_trade, hm_trade, hopt, _⟩ :=
    exists_optimal_profitAssignment (centralResidualSubgraph TSet feasTV m₀) tripProfit
  exact ⟨m_trade, hm_trade, hopt, isFeasibleAssignment_centralAugment hm₀ hm_trade,
    (assignmentProfit_centralAugment tripProfit hm_trade).trans (by rw [hopt,
      maxCentralResidualProfit_def])⟩

end CentralResidualOptimizationAPI

/-! ### 3. Shared-ride proportional information-fee splitting -/

/-- Information-price payment transferred to the first request-selling platform on a two-request
shared ride of profit `p` at information-price rate `γ`, weighted by standalone individual profits
`π_j` and `π_k`. -/
noncomputable def sharedTradeFeeSeller1 (γ p π_j π_k : ℝ) : ℝ :=
  γ * p * (π_j / (π_j + π_k))

/-- Information-price payment transferred to the second request-selling platform on a two-request
shared ride of profit `p` at information-price rate `γ`, weighted by standalone individual profits
`π_j` and `π_k`. -/
noncomputable def sharedTradeFeeSeller2 (γ p π_j π_k : ℝ) : ℝ :=
  γ * p * (π_k / (π_j + π_k))

/-- General finite-trip proportional information-price fee paid for request `r ∈ T` on a shared
trip `T` of profit `p` at information-price rate `γ` under request weight function `weight`. -/
noncomputable def tripTradeFee {Req : Type*} (T : Finset Req) (γ p : ℝ)
    (weight : Req → ℝ) (r : Req) : ℝ :=
  γ * p * (weight r / ∑ r' ∈ T, weight r')

section CentralFeeSplitAPI

theorem sharedTradeFeeSeller1_def (γ p π_j π_k : ℝ) :
    sharedTradeFeeSeller1 γ p π_j π_k = γ * p * (π_j / (π_j + π_k)) := by
  unfold sharedTradeFeeSeller1; rfl

theorem sharedTradeFeeSeller2_def (γ p π_j π_k : ℝ) :
    sharedTradeFeeSeller2 γ p π_j π_k = γ * p * (π_k / (π_j + π_k)) := by
  unfold sharedTradeFeeSeller2; rfl

theorem tripTradeFee_def {Req : Type*} (T : Finset Req) (γ p : ℝ) (weight : Req → ℝ) (r : Req) :
    tripTradeFee T γ p weight r = γ * p * (weight r / ∑ r' ∈ T, weight r') := by
  unfold tripTradeFee; rfl

/-- Exact fee budget balance for a two-request shared ride when `0 < π_j + π_k`: the two seller
payments sum to the total information price `γ * p`. -/
theorem sharedTradeFeeSeller1_add_sharedTradeFeeSeller2 {γ p π_j π_k : ℝ}
    (hsum : 0 < π_j + π_k) :
    sharedTradeFeeSeller1 γ p π_j π_k + sharedTradeFeeSeller2 γ p π_j π_k = γ * p := by
  unfold sharedTradeFeeSeller1 sharedTradeFeeSeller2
  rw [← mul_add, ← add_div, div_self hsum.ne', mul_one]

/-- Retained profit of the operating platform on a two-request shared ride after distributing
proportional information fees equals `(1 - γ) * p`. -/
theorem sharedTrade_operator_retained_profit {γ p π_j π_k : ℝ} (hsum : 0 < π_j + π_k) :
    p - (sharedTradeFeeSeller1 γ p π_j π_k + sharedTradeFeeSeller2 γ p π_j π_k) =
      (1 - γ) * p := by
  rw [sharedTradeFeeSeller1_add_sharedTradeFeeSeller2 hsum]
  ring

/-- Mutual profit gain on a two-request shared ride: when `0 < γ < 1`, `0 < p`, `0 < π_j`, and
`0 < π_k`, both request-selling platforms receive strictly positive payments summing to `γ * p`, and
the vehicle-operating platform retains strictly positive net profit `(1 - γ) * p`. -/
theorem sharedTrade_mutual_profit_gain {γ p π_j π_k : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hp : 0 < p) (hπ_j : 0 < π_j) (hπ_k : 0 < π_k) :
    sharedTradeFeeSeller1 γ p π_j π_k + sharedTradeFeeSeller2 γ p π_j π_k = γ * p ∧
    p - (sharedTradeFeeSeller1 γ p π_j π_k + sharedTradeFeeSeller2 γ p π_j π_k) =
      (1 - γ) * p ∧
    0 < sharedTradeFeeSeller1 γ p π_j π_k ∧
    0 < sharedTradeFeeSeller2 γ p π_j π_k ∧
    0 < p - (sharedTradeFeeSeller1 γ p π_j π_k + sharedTradeFeeSeller2 γ p π_j π_k) := by
  have hsum : 0 < π_j + π_k := add_pos hπ_j hπ_k
  have hγp : 0 < γ * p := mul_pos hγ₀ hp
  refine ⟨sharedTradeFeeSeller1_add_sharedTradeFeeSeller2 hsum,
    sharedTrade_operator_retained_profit hsum, ?_, ?_, ?_⟩
  · rw [sharedTradeFeeSeller1_def]
    exact mul_pos hγp (div_pos hπ_j hsum)
  · rw [sharedTradeFeeSeller2_def]
    exact mul_pos hγp (div_pos hπ_k hsum)
  · rw [sharedTrade_operator_retained_profit hsum]
    exact mul_pos (sub_pos.mpr hγ₁) hp

/-- Exact fee budget balance for general finite-trip weighted fees when the total trip weight is
strictly positive. -/
theorem sum_tripTradeFee {Req : Type*} {T : Finset Req} {γ p : ℝ} {weight : Req → ℝ}
    (hsum : 0 < ∑ r ∈ T, weight r) :
    ∑ r ∈ T, tripTradeFee T γ p weight r = γ * p := by
  simp only [tripTradeFee, div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [mul_inv_cancel₀ hsum.ne', mul_one]

/-- Operating platform's retained profit after paying finite-trip weighted fees equals
`(1 - γ) * p`. -/
theorem tripTrade_operator_retained_profit {Req : Type*} {T : Finset Req} {γ p : ℝ}
    {weight : Req → ℝ} (hsum : 0 < ∑ r ∈ T, weight r) :
    p - ∑ r ∈ T, tripTradeFee T γ p weight r = (1 - γ) * p := by
  rw [sum_tripTradeFee hsum]
  ring

/-- On a single-request trip `{r}` with positive weight, `tripTradeFee` equals the full information
price `γ * p`. -/
theorem tripTradeFee_singleton {Req : Type*} {r : Req} {γ p : ℝ} {weight : Req → ℝ}
    (hw : 0 < weight r) :
    tripTradeFee {r} γ p weight r = γ * p := by
  simp [tripTradeFee, div_self hw.ne']

/-- Specialization of `tripTradeFee` on a two-request trip `{r₁, r₂}` (`r₁ ≠ r₂`) to
`sharedTradeFeeSeller1` and `sharedTradeFeeSeller2`. -/
theorem tripTradeFee_pair {Req : Type*} [DecidableEq Req] {r₁ r₂ : Req} (hne : r₁ ≠ r₂)
    (γ p : ℝ) (weight : Req → ℝ) :
    tripTradeFee {r₁, r₂} γ p weight r₁ =
      sharedTradeFeeSeller1 γ p (weight r₁) (weight r₂) ∧
    tripTradeFee {r₁, r₂} γ p weight r₂ =
      sharedTradeFeeSeller2 γ p (weight r₁) (weight r₂) := by
  simp [tripTradeFee, sharedTradeFeeSeller1, sharedTradeFeeSeller2, Finset.sum_pair hne]

end CentralFeeSplitAPI

end Papers.arxiv_2204_03616
