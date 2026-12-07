module

public import PaperLib.Topology.Connected.SierpinskiContinuum
public import Mathlib.Data.Set.Card

/-!
# Regular Curves and Local Connectedness of Regular Continua

A topological space $X$ is a *regular curve* (in the sense of Menger and Urysohn) if every point
admits a neighborhood basis of open sets with finite boundary; it has *order at most $n$* if the
boundaries can be chosen of cardinality at most $n$, and *almost order at most $n$* if every
nonempty open set contains a nonempty open subset with boundary of cardinality at most $n$.

This module establishes:
1. Basic predicates `TopologicalSpace.IsRegularCurve`,
   `TopologicalSpace.IsRegularCurveOfOrderLe`, and
   `TopologicalSpace.IsRegularCurveOfAlmostOrderLe`, together with their `_def`/`_iff` APIs and
   invariance under homeomorphisms (`TopologicalSpace.IsRegularCurve.of_homeomorph`,
   `Homeomorph.isRegularCurve_iff`).
2. Local connectedness of compact Hausdorff connected regular curves
   (`TopologicalSpace.IsRegularCurve.locallyConnectedSpace`), proved via the
   Janiszewski–Kuratowski boundary bumping theorem
   (`TopologicalSpace.closure_connectedComponentIn_inter_frontier_nonempty`).
3. Equivalence on locally connected spaces between almost order $\le n$ and having nonempty
   *connected* open subsets of boundary cardinality $\le n$ in every nonempty open set
   (`TopologicalSpace.isRegularCurveOfAlmostOrderLe_iff_connected`).
4. Positive and negative witnesses: the unit interval $[0, 1]$ is a regular curve of order at most
   $2$ (`TopologicalSpace.isRegularCurveOfOrderLe_unitInterval`), whereas the unit square
   $[0, 1] \times [0, 1]$ is not a regular curve
   (`TopologicalSpace.not_isRegularCurve_prod_unitInterval`).

## Main declarations

- `TopologicalSpace.IsRegularCurve`, `TopologicalSpace.isRegularCurve_def`,
  `TopologicalSpace.isRegularCurve_iff`, `TopologicalSpace.IsRegularCurve.of_homeomorph`,
  `Homeomorph.isRegularCurve_iff`.
- `TopologicalSpace.IsRegularCurveOfOrderLe`, `TopologicalSpace.isRegularCurveOfOrderLe_def`,
  `TopologicalSpace.isRegularCurveOfOrderLe_iff`,
  `TopologicalSpace.IsRegularCurveOfOrderLe.isRegularCurve`.
- `TopologicalSpace.IsRegularCurveOfAlmostOrderLe`,
  `TopologicalSpace.isRegularCurveOfAlmostOrderLe_def`,
  `TopologicalSpace.isRegularCurveOfAlmostOrderLe_iff`,
  `TopologicalSpace.IsRegularCurveOfAlmostOrderLe.isRegularCurve`,
  `TopologicalSpace.IsRegularCurveOfOrderLe.isRegularCurveOfAlmostOrderLe`.
- `TopologicalSpace.IsRegularCurve.locallyConnectedSpace`.
- `TopologicalSpace.isRegularCurveOfAlmostOrderLe_iff_connected`.
- `TopologicalSpace.isRegularCurveOfOrderLe_unitInterval`,
  `TopologicalSpace.not_isRegularCurve_prod_unitInterval`.
-/

@[expose] public section

namespace TopologicalSpace

open Set
open scoped Topology

section Definitions

/-- A topological space `X` is a *regular curve* (in the Menger–Urysohn sense) if every point
`x : X` has a neighborhood basis of open sets `V` with finite boundary `frontier V`. -/
def IsRegularCurve (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ (frontier V).Finite

/-- Definitional unfolding of `TopologicalSpace.IsRegularCurve`. -/
theorem isRegularCurve_def (X : Type*) [TopologicalSpace X] :
    IsRegularCurve X =
      ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
        ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ (frontier V).Finite :=
  rfl

@[simp, grind =]
theorem isRegularCurve_iff {X : Type*} [TopologicalSpace X] :
    IsRegularCurve X ↔
      ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
        ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ (frontier V).Finite :=
  Iff.rfl

private lemma image_frontier_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (s : Set X) : e '' frontier s = frontier (e '' s) := by
  rw [frontier, frontier, Set.image_sdiff e.injective, e.image_closure s, e.image_interior s]

/-- Being a regular curve is preserved under homeomorphisms. -/
theorem IsRegularCurve.of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsRegularCurve X) (e : X ≃ₜ Y) : IsRegularCurve Y := by
  intro y U hU hy
  obtain ⟨V₀, hV₀_open, hxV₀, hV₀U, hV₀_fin⟩ :=
    hX (e.symm y) (e ⁻¹' U) (hU.preimage e.continuous) (by simpa using hy)
  refine ⟨e '' V₀, e.isOpenMap V₀ hV₀_open, ⟨e.symm y, hxV₀, e.apply_symm_apply y⟩, ?_, ?_⟩
  · rintro _ ⟨z, hzV₀, rfl⟩
    exact hV₀U hzV₀
  · rw [← image_frontier_homeomorph e V₀]
    exact hV₀_fin.image e

/-- Homeomorphic topological spaces are regular curves simultaneously. -/
theorem _root_.Homeomorph.isRegularCurve_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : IsRegularCurve X ↔ IsRegularCurve Y :=
  ⟨fun h ↦ h.of_homeomorph e, fun h ↦ h.of_homeomorph e.symm⟩

/-- A topological space `X` is a *regular curve of order at most `n`* if it is a regular curve and
every point `x : X` has arbitrarily small open neighborhoods `V` with `(frontier V).encard ≤ n`. -/
def IsRegularCurveOfOrderLe (X : Type*) [TopologicalSpace X] (n : ℕ) : Prop :=
  IsRegularCurve X ∧
    ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ (frontier V).encard ≤ n

/-- Definitional unfolding of `TopologicalSpace.IsRegularCurveOfOrderLe`. -/
theorem isRegularCurveOfOrderLe_def (X : Type*) [TopologicalSpace X] (n : ℕ) :
    IsRegularCurveOfOrderLe X n =
      (IsRegularCurve X ∧
        ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
          ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ (frontier V).encard ≤ n) :=
  rfl

@[simp, grind =]
theorem isRegularCurveOfOrderLe_iff {X : Type*} [TopologicalSpace X] {n : ℕ} :
    IsRegularCurveOfOrderLe X n ↔
      IsRegularCurve X ∧
        ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
          ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ (frontier V).encard ≤ n :=
  Iff.rfl

/-- Every regular curve of order at most `n` is a regular curve. -/
theorem IsRegularCurveOfOrderLe.isRegularCurve {X : Type*} [TopologicalSpace X] {n : ℕ}
    (h : IsRegularCurveOfOrderLe X n) : IsRegularCurve X :=
  h.1

/-- A topological space `X` is a *regular curve of almost order at most `n`* if it is a regular
curve and every nonempty open set `U ⊆ X` contains a nonempty open subset `V ⊆ U` with
`(frontier V).encard ≤ n`. -/
def IsRegularCurveOfAlmostOrderLe (X : Type*) [TopologicalSpace X] (n : ℕ) : Prop :=
  IsRegularCurve X ∧
    ∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ (frontier V).encard ≤ n

/-- Definitional unfolding of `TopologicalSpace.IsRegularCurveOfAlmostOrderLe`. -/
theorem isRegularCurveOfAlmostOrderLe_def (X : Type*) [TopologicalSpace X] (n : ℕ) :
    IsRegularCurveOfAlmostOrderLe X n =
      (IsRegularCurve X ∧
        ∀ U : Set X, IsOpen U → U.Nonempty →
          ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ (frontier V).encard ≤ n) :=
  rfl

@[simp, grind =]
theorem isRegularCurveOfAlmostOrderLe_iff {X : Type*} [TopologicalSpace X] {n : ℕ} :
    IsRegularCurveOfAlmostOrderLe X n ↔
      IsRegularCurve X ∧
        ∀ U : Set X, IsOpen U → U.Nonempty →
          ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ (frontier V).encard ≤ n :=
  Iff.rfl

/-- Every regular curve of almost order at most `n` is a regular curve. -/
theorem IsRegularCurveOfAlmostOrderLe.isRegularCurve {X : Type*} [TopologicalSpace X] {n : ℕ}
    (h : IsRegularCurveOfAlmostOrderLe X n) : IsRegularCurve X :=
  h.1

/-- Every regular curve of order at most `n` has almost order at most `n`. -/
theorem IsRegularCurveOfOrderLe.isRegularCurveOfAlmostOrderLe {X : Type*} [TopologicalSpace X]
    {n : ℕ} (h : IsRegularCurveOfOrderLe X n) : IsRegularCurveOfAlmostOrderLe X n := by
  refine ⟨h.1, fun U hU ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨V, hV_open, hxV, hVU, hV_card⟩ := h.2 x U hU hx
  exact ⟨V, hV_open, ⟨x, hxV⟩, hVU, hV_card⟩

end Definitions

section LocalConnectedness

private lemma exists_isOpen_subset_connectedComponentIn {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [ConnectedSpace X] (hX : IsRegularCurve X) {U : Set X}
    (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ connectedComponentIn U x := by
  obtain ⟨U₁, W₁, hU₁_open, hW₁_open, hxU₁, hUcW₁, hU₁W₁_disj⟩ :=
    normal_separation isClosed_singleton hU.isClosed_compl
      (disjoint_singleton_left.mpr (notMem_compl_iff.mpr hx))
  have hU₁_cl_U : closure U₁ ⊆ U := by
    have hdisj_cl : Disjoint (closure U₁) W₁ := hU₁W₁_disj.closure_left hW₁_open
    exact fun z hz ↦ by_contra fun hzU ↦ disjoint_left.mp hdisj_cl hz (hUcW₁ hzU)
  obtain ⟨V, hV_open, hxV, hVU₁, hV_fr_fin⟩ := hX x U₁ hU₁_open (hxU₁ rfl)
  have hV_cl_U : closure V ⊆ U := (closure_mono hVU₁).trans hU₁_cl_U
  by_cases hV_univ : V = Set.univ
  · have hU_univ : U = Set.univ :=
      eq_univ_of_univ_subset (hV_univ ▸ subset_closure.trans hV_cl_U)
    refine ⟨Set.univ, isOpen_univ, mem_univ x, fun z _ ↦ ?_⟩
    rw [hU_univ]
    exact isConnected_univ.isPreconnected.subset_connectedComponentIn (mem_univ x) (subset_univ _)
      (mem_univ z)
  · let Y : X → Set X := fun e ↦
      ⋃ z ∈ {z ∈ V | e ∈ closure (connectedComponentIn V z)}, closure (connectedComponentIn V z)
    have hY_cl_preconn : ∀ e : X, IsPreconnected (closure (Y e)) := by
      intro e
      have hYe_eq :
          Y e = ⋃₀ ((fun z ↦ closure (connectedComponentIn V z)) ''
            {z ∈ V | e ∈ closure (connectedComponentIn V z)}) :=
        (sUnion_image _ _).symm
      have hYe_preconn : IsPreconnected (Y e) := by
        rw [hYe_eq]
        refine isPreconnected_sUnion e _ ?_ ?_
        · rintro _ ⟨z, hz, rfl⟩
          exact hz.2
        · rintro _ ⟨z, _, rfl⟩
          exact isPreconnected_connectedComponentIn.closure
      exact hYe_preconn.closure
    have hY_cl_sub_U : ∀ e : X, closure (Y e) ⊆ U := by
      intro e
      have hYe_sub : Y e ⊆ closure V := by
        refine iUnion₂_subset fun z _ ↦ ?_
        exact closure_mono (connectedComponentIn_subset V z)
      exact (closure_mono hYe_sub).trans (by rw [closure_closure]; exact hV_cl_U)
    have hY_cl_sub_comp : ∀ e : X, x ∈ closure (Y e) →
        closure (Y e) ⊆ connectedComponentIn U x := fun e hxe ↦
      (hY_cl_preconn e).subset_connectedComponentIn hxe (hY_cl_sub_U e)
    let Fbad : Set X := {e ∈ frontier V | x ∉ closure (Y e)}
    have hFbad_fin : Fbad.Finite := hV_fr_fin.subset fun _ h ↦ h.1
    let W : Set X := V ∩ ⋂ e ∈ Fbad, (closure (Y e))ᶜ
    refine ⟨W, hV_open.inter (hFbad_fin.isOpen_biInter fun _ _ ↦ isClosed_closure.isOpen_compl),
      ⟨hxV, mem_iInter₂.mpr fun _ he ↦ he.2⟩, ?_⟩
    intro z hzW
    obtain ⟨e, he_cl, he_fr⟩ :=
      closure_connectedComponentIn_inter_frontier_nonempty hV_open hV_univ hzW.1
    have hz_Ye : z ∈ closure (Y e) :=
      subset_closure (mem_biUnion ⟨hzW.1, he_cl⟩ (subset_closure (mem_connectedComponentIn hzW.1)))
    have he_not_bad : e ∉ Fbad := fun he_bad ↦
      (mem_iInter₂.mp hzW.2 e he_bad) hz_Ye
    have hx_Ye : x ∈ closure (Y e) := by_contra fun hx_not ↦ he_not_bad ⟨he_fr, hx_not⟩
    exact hY_cl_sub_comp e hx_Ye hz_Ye

/-- Every compact Hausdorff connected regular curve (regular continuum) is locally connected. -/
theorem IsRegularCurve.locallyConnectedSpace {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [ConnectedSpace X] (hX : IsRegularCurve X) : LocallyConnectedSpace X := by
  rw [locallyConnectedSpace_iff_connectedComponentIn_open]
  intro U hU x _
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨W, hW_open, hyW, hW_sub⟩ :=
    exists_isOpen_subset_connectedComponentIn hX hU (connectedComponentIn_subset U x hy)
  rw [← connectedComponentIn_eq hy] at hW_sub
  exact Filter.mem_of_superset (hW_open.mem_nhds hyW) hW_sub

private lemma frontier_connectedComponentIn_subset {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {V : Set X} (hV : IsOpen V) (y : X) :
    frontier (connectedComponentIn V y) ⊆ frontier V := by
  let W : Set X := connectedComponentIn V y
  have hW_open : IsOpen W := hV.connectedComponentIn
  intro z hz
  rw [hW_open.frontier_eq] at hz
  rw [hV.frontier_eq]
  refine ⟨closure_mono (connectedComponentIn_subset V y) hz.1, fun hzV ↦ ?_⟩
  let W' : Set X := connectedComponentIn V z
  have hW'_open : IsOpen W' := hV.connectedComponentIn
  obtain ⟨w, hwW', hwW⟩ := mem_closure_iff.mp hz.1 W' hW'_open (mem_connectedComponentIn hzV)
  have hcomp_eq : connectedComponentIn V z = connectedComponentIn V y :=
    (connectedComponentIn_eq hwW').trans (connectedComponentIn_eq hwW).symm
  refine hz.2 ?_
  change z ∈ connectedComponentIn V y
  rw [← hcomp_eq]
  exact mem_connectedComponentIn hzV

/-- On a locally connected space, a regular curve has almost order at most `n` if and only if
every nonempty open set contains a nonempty *connected* open subset whose boundary has
cardinality at most `n`. -/
theorem isRegularCurveOfAlmostOrderLe_iff_connected {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {n : ℕ} :
    IsRegularCurveOfAlmostOrderLe X n ↔
      IsRegularCurve X ∧
        ∀ U : Set X, IsOpen U → U.Nonempty →
          ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ IsConnected V ∧ V ⊆ U ∧ (frontier V).encard ≤ n := by
  refine ⟨fun ⟨hreg, h⟩ ↦ ⟨hreg, fun U hU hUne ↦ ?_⟩, fun ⟨hreg, h⟩ ↦ ⟨hreg, fun U hU hUne ↦ ?_⟩⟩
  · obtain ⟨V, hV_open, ⟨y, hyV⟩, hVU, hV_card⟩ := h U hU hUne
    exact ⟨connectedComponentIn V y, hV_open.connectedComponentIn,
      ⟨y, mem_connectedComponentIn hyV⟩, isConnected_connectedComponentIn_iff.mpr hyV,
      (connectedComponentIn_subset V y).trans hVU,
      (Set.encard_le_encard (frontier_connectedComponentIn_subset hV_open y)).trans hV_card⟩
  · obtain ⟨V, hV_open, hV_ne, _, hVU, hV_card⟩ := h U hU hUne
    exact ⟨V, hV_open, hV_ne, hVU, hV_card⟩

end LocalConnectedness

section Witnesses

private lemma exists_isOpen_unitInterval_frontier_encard_le_two (x : unitInterval)
    {U : Set unitInterval} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ V : Set unitInterval, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ (frontier V).encard ≤ 2 := by
  obtain ⟨U₀, hU₀_open, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU₀_open (x : ℝ) hx
  let a : ℝ := (x : ℝ) - ε
  let b : ℝ := (x : ℝ) + ε
  let V : Set unitInterval := (Subtype.val : unitInterval → ℝ) ⁻¹' Ioo a b
  have hV_open : IsOpen V := isOpen_Ioo.preimage continuous_subtype_val
  have hxV : x ∈ V := by
    change (x : ℝ) ∈ Ioo a b
    exact ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hVU : V ⊆ (Subtype.val : unitInterval → ℝ) ⁻¹' U₀ := fun z hz ↦
    hball (Real.ball_eq_Ioo (x : ℝ) ε ▸ hz)
  have hV_cl : closure V ⊆ (Subtype.val : unitInterval → ℝ) ⁻¹' Icc a b :=
    (isClosed_Icc.preimage continuous_subtype_val).closure_subset_iff.mpr
      (preimage_mono Ioo_subset_Icc_self)
  have hfr_sub : frontier V ⊆ {z : unitInterval | (z : ℝ) = a ∨ (z : ℝ) = b} := by
    intro z hz
    rw [hV_open.frontier_eq] at hz
    have hz_icc : (z : ℝ) ∈ Icc a b := hV_cl hz.1
    have hz_not_ioo : ¬ ((z : ℝ) ∈ Ioo a b) := hz.2
    rcases le_iff_eq_or_lt.mp hz_icc.1 with hza | hza
    · exact Or.inl hza.symm
    · rcases le_iff_eq_or_lt.mp hz_icc.2 with hzb | hzb
      · exact Or.inr hzb
      · exact False.elim (hz_not_ioo ⟨hza, hzb⟩)
  have hfr_card : (frontier V).encard ≤ 2 := by
    have himg_sub : (Subtype.val : unitInterval → ℝ) '' frontier V ⊆ ({a, b} : Set ℝ) := by
      rintro _ ⟨z, hz, rfl⟩
      rcases hfr_sub hz with hza | hzb
      · exact mem_insert_iff.mpr (Or.inl hza)
      · exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr hzb))
    calc (frontier V).encard
        = ((Subtype.val : unitInterval → ℝ) '' frontier V).encard :=
          (Subtype.val_injective.encard_image _).symm
      _ ≤ ({a, b} : Set ℝ).encard := Set.encard_le_encard himg_sub
      _ ≤ 2 := (({b} : Set ℝ).encard_insert_le a).trans (by norm_num)
  exact ⟨V, hV_open, hxV, hVU, hfr_card⟩

/-- The closed unit interval `[0, 1]` is a regular curve of order at most `2`. -/
theorem isRegularCurveOfOrderLe_unitInterval : IsRegularCurveOfOrderLe unitInterval 2 := by
  refine ⟨fun x U hU hx ↦ ?_, exists_isOpen_unitInterval_frontier_encard_le_two⟩
  obtain ⟨V, hV_open, hxV, hVU, hV_card⟩ :=
    exists_isOpen_unitInterval_frontier_encard_le_two x hU hx
  refine ⟨V, hV_open, hxV, hVU, Set.encard_lt_top_iff.mp ?_⟩
  exact hV_card.trans_lt (by decide : (2 : ℕ∞) < ⊤)

/-- The unit square `[0, 1] × [0, 1]` is not a regular curve. -/
theorem not_isRegularCurve_prod_unitInterval : ¬ IsRegularCurve (unitInterval × unitInterval) := by
  intro hreg
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p₀ : unitInterval × unitInterval := (half, half)
  let U : Set (unitInterval × unitInterval) :=
    {p | (1 / 4 : ℝ) < p.1 ∧ (p.1 : ℝ) < 3 / 4 ∧ (1 / 4 : ℝ) < p.2 ∧ (p.2 : ℝ) < 3 / 4}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {p : unitInterval × unitInterval | (1 / 4 : ℝ) < p.1} :=
      isOpen_Ioi.preimage (continuous_subtype_val.comp continuous_fst)
    have h2 : IsOpen {p : unitInterval × unitInterval | (p.1 : ℝ) < 3 / 4} :=
      isOpen_Iio.preimage (continuous_subtype_val.comp continuous_fst)
    have h3 : IsOpen {p : unitInterval × unitInterval | (1 / 4 : ℝ) < p.2} :=
      isOpen_Ioi.preimage (continuous_subtype_val.comp continuous_snd)
    have h4 : IsOpen {p : unitInterval × unitInterval | (p.2 : ℝ) < 3 / 4} :=
      isOpen_Iio.preimage (continuous_subtype_val.comp continuous_snd)
    exact h1.inter (h2.inter (h3.inter h4))
  have hp₀U : p₀ ∈ U := by norm_num [p₀, half, U]
  obtain ⟨V, hV_open, hp₀V, hVU, hV_fr_fin⟩ := hreg p₀ U hU_open hp₀U
  let slice : Set ℝ := {t : ℝ | ∃ ht : (0 : ℝ) ≤ t ∧ t ≤ 1, ((⟨t, ht⟩ : unitInterval), half) ∈ V}
  have hslice_open : IsOpen slice := by
    let emb : ℝ → unitInterval × unitInterval := fun t ↦ (Set.projIcc 0 1 zero_le_one t, half)
    have hemb_cont : Continuous emb :=
      (continuous_projIcc.comp continuous_id).prodMk continuous_const
    have hslice_eq : slice = emb ⁻¹' V := by
      ext t
      simp only [slice, emb, mem_ofPred_eq, mem_preimage]
      constructor
      · rintro ⟨ht, hmem⟩
        have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one t = ⟨t, ht⟩ :=
          Set.projIcc_of_mem zero_le_one ht
        rwa [hproj]
      · intro hmem
        have hproj_mem :
            ((Set.projIcc (0 : ℝ) 1 zero_le_one t : unitInterval) : ℝ) ∈ Icc (0 : ℝ) 1 :=
          (Set.projIcc (0 : ℝ) 1 zero_le_one t).2
        have ht_icc : t ∈ Icc (0 : ℝ) 1 := by
          by_contra ht_not
          have hnot_and : ¬ ((0 : ℝ) ≤ t ∧ t ≤ 1) := ht_not
          rcases not_and_or.mp hnot_and with hlt | hgt
          · push Not at hlt
            have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one t = 0 :=
              Set.projIcc_of_le_left zero_le_one (le_of_lt hlt)
            rw [h0] at hmem
            have h0U : ((0 : unitInterval), half) ∈ U := hVU hmem
            change (1 / 4 : ℝ) < (0 : ℝ) ∧ _ at h0U
            norm_num at h0U
          · push Not at hgt
            have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one t = 1 :=
              Set.projIcc_of_right_le zero_le_one (le_of_lt hgt)
            rw [h1] at hmem
            have h1U : ((1 : unitInterval), half) ∈ U := hVU hmem
            change _ ∧ (1 : ℝ) < 3 / 4 ∧ _ at h1U
            norm_num at h1U
        have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one t = ⟨t, ht_icc⟩ :=
          Set.projIcc_of_mem zero_le_one ht_icc
        rw [hproj] at hmem
        exact ⟨ht_icc, hmem⟩
    rw [hslice_eq]
    exact hV_open.preimage hemb_cont
  have hhalf_slice : (1 / 2 : ℝ) ∈ slice := ⟨⟨by norm_num, by norm_num⟩, hp₀V⟩
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hslice_open (1 / 2 : ℝ) hhalf_slice
  let r : ℝ := min (1 / 8) δ
  have hr_pos : 0 < r := lt_min (by norm_num) hδ_pos
  let J : Set ℝ := Ioo (1 / 2 - r) (1 / 2 + r)
  have hfr_hits : ∀ t ∈ J, ∃ q ∈ frontier V, (q.1 : ℝ) = t := by
    intro t htJ
    have ht_ball : t ∈ Metric.ball (1 / 2 : ℝ) δ := by
      rw [Real.ball_eq_Ioo]
      have hr_le : r ≤ δ := min_le_right _ _
      exact ⟨by linarith [htJ.1], by linarith [htJ.2]⟩
    obtain ⟨ht01, htV⟩ := hδ_ball ht_ball
    let xt : unitInterval := ⟨t, ht01⟩
    let embY : ℝ → unitInterval × unitInterval := fun y ↦ (xt, Set.projIcc 0 1 zero_le_one y)
    have hembY_cont : Continuous embY :=
      continuous_const.prodMk continuous_projIcc
    let seg : Set (unitInterval × unitInterval) := embY '' Icc (1 / 8 : ℝ) (7 / 8 : ℝ)
    have hseg_preconn : IsPreconnected seg :=
      (isConnected_Icc (by norm_num : (1 / 8 : ℝ) ≤ 7 / 8)).isPreconnected.image
        embY hembY_cont.continuousOn
    by_contra hno_fr
    have hdisj_fr : Disjoint seg (frontier V) := by
      refine disjoint_left.mpr fun q hq_seg hq_fr ↦ hno_fr ⟨q, hq_fr, ?_⟩
      rcases hq_seg with ⟨y, _, rfl⟩
      rfl
    have hseg_cov : seg ⊆ V ∪ (closure V)ᶜ := by
      intro q hq_seg
      by_cases hqV : q ∈ V
      · exact Or.inl hqV
      · refine Or.inr fun hq_cl ↦ disjoint_left.mp hdisj_fr hq_seg ?_
        rw [hV_open.frontier_eq]
        exact ⟨hq_cl, hqV⟩
    have hq₁_seg : (xt, half) ∈ seg := by
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one (1 / 2 : ℝ) = half :=
        Set.projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩
      exact Prod.ext rfl hproj
    have hseg_sub_V : seg ⊆ V :=
      hseg_preconn.subset_left_of_subset_union hV_open isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_right (compl_subset_compl.mpr subset_closure))
        hseg_cov ⟨(xt, half), hq₁_seg, htV⟩
    let eighth : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
    have hq₂_seg : (xt, eighth) ∈ seg := by
      refine ⟨1 / 8, ⟨by norm_num, by norm_num⟩, ?_⟩
      have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one (1 / 8 : ℝ) = eighth :=
        Set.projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩
      exact Prod.ext rfl hproj
    have hq₂U : (xt, eighth) ∈ U := hVU (hseg_sub_V hq₂_seg)
    change _ ∧ _ ∧ (1 / 4 : ℝ) < (1 / 8 : ℝ) ∧ _ at hq₂U
    norm_num at hq₂U
  have hJ_sub_img : J ⊆ (fun q : unitInterval × unitInterval ↦ (q.1 : ℝ)) '' frontier V := by
    intro t htJ
    obtain ⟨q, hq_fr, hqt⟩ := hfr_hits t htJ
    exact ⟨q, hq_fr, hqt⟩
  have hJ_fin : J.Finite :=
    (hV_fr_fin.image (fun q : unitInterval × unitInterval ↦ (q.1 : ℝ))).subset hJ_sub_img
  exact (Set.Ioo_infinite (by linarith : (1 / 2 : ℝ) - r < 1 / 2 + r)) hJ_fin

end Witnesses

end TopologicalSpace
