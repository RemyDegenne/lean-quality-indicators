module

public import PaperLib.Topology.CompactOpen.CoreCompact
public import PaperLib.Topology.Order.LowerSpectral
public import PaperLib.Topology.Order.ScottLawson
public import Mathlib.Order.Minimal
public import Mathlib.Order.Zorn
public import Mathlib.Topology.Order.LowerUpperTopology
public import Mathlib.Topology.Order.ScottTopology
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Sober

import Mathlib.Topology.Inseparable

/-!
# Sober Spaces as Monotone Convergence Spaces and Core-Compact Scott Products

This module establishes two foundational results connecting sobriety, the specialization order,
and Scott topologies on products of directed-complete posets:

1. **Sober spaces as monotone convergence spaces** (Gierz et al., *Continuous Lattices and
   Domains*, Exercise O-5.15): every sober space (`[QuasiSober X] [T0Space X]`) is directed-complete
   in its specialization order (`Topology.quasiSober_isDirectedComplete`), every open set is
   Scott-open (`Topology.IsOpen.isScottOpen_of_quasiSober`), every closed set is closed under
   directed suprema (`Topology.IsClosed.dirSupClosed_of_quasiSober`) and equals the lower closure
   of its maximal elements (`Topology.IsClosed.eq_lowerClosure_maximals_of_quasiSober`), every $T_0$
   topology refines the upper topology of its specialization order (`Topology.upper_le_of_t0Space`),
   and the specialization order of a $T_1$ space is discrete
   (`Topology.specializationOrder_eq_discrete_of_t1Space`).
2. **Core-compactness of posets and Scott products** (Gierz et al., Exercise II-4.26; Jia, 2018,
   Theorem 2.5.7): for a partial order `L : Type u`, core-compactness of
   `Topology.WithScott L` is equivalent to the Scott topology on `S × L` coinciding with the
   product of the Scott topologies on `S` and `L` for all dcpos `S : Type u`, for all complete
   lattices `S : Type u`, and for `S = TopologicalSpace.Opens (Topology.WithScott L)`
   (`Topology.IsScott.isContinuousPreorder_opens_tfae`), together with a non-vacuity witness on
   `Bool` (`Topology.WithScott.coreCompactSpace_bool`).

## Main declarations

- `Topology.quasiSober_isDirectedComplete`: every sober space (`[QuasiSober X] [T0Space X]`) is
  directed-complete in its specialization order `specializationOrder X`.
- `Topology.IsOpen.isScottOpen_of_quasiSober`: every open set in a sober space is Scott-open with
  respect to `specializationOrder X`.
- `Topology.IsClosed.dirSupClosed_of_quasiSober`: every closed set in a sober space is closed under
  nonempty directed suprema in `specializationOrder X`.
- `Topology.IsClosed.eq_lowerClosure_maximals_of_quasiSober`: every closed subset `C` of a sober
  space equals the lower closure of `{m | Maximal (· ∈ C) m}` in `specializationOrder X`.
- `Topology.upper_le_of_t0Space`: on any $T_0$ space `X`, the upper topology of
  `specializationOrder X` is coarser than or equal to the topology of `X`.
- `Topology.specializationOrder_eq_discrete_of_t1Space`: on any $T_1$ space `X`, the specialization
  order is discrete (`(specializationOrder X).le x y ↔ x = y`).
- `Topology.IsScott.isContinuousPreorder_opens_tfae`: four-way equivalence characterizing
  core-compactness of `Topology.WithScott L` for a partial order `L : Type u` via coincidence of
  the Scott topology on `S × L` with the product of Scott topologies.
- `Topology.WithScott.coreCompactSpace_bool`: non-vacuity witness on `Bool`.

## Formalization notes

None.
-/

public section

open Filter Set TopologicalSpace Topology

universe u

namespace Topology

private lemma isUpperSet_scott_univ {P : Type*} [Preorder P] {U : Set P}
    (hU : IsOpen[Topology.scott P Set.univ] U) : IsUpperSet U := by
  let : TopologicalSpace P := Topology.scott P Set.univ
  have : Topology.IsScott P Set.univ := ⟨rfl⟩
  exact Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) hU

private lemma isOpen_scott_univ_iff_preorder {P : Type*} [Preorder P] {U : Set P} :
    IsOpen[Topology.scott P Set.univ] U ↔ IsUpperSet U ∧ DirSupInacc U := by
  let : TopologicalSpace P := Topology.scott P Set.univ
  have : Topology.IsScott P Set.univ := ⟨rfl⟩
  rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ),
    dirSupInaccOn_univ]

/-! ### 1. Sober Spaces as Monotone Convergence Spaces -/

section MonotoneConvergence

attribute [local instance] specializationOrder

private lemma isIrreducible_of_directedOn_specialization {X : Type*} [TopologicalSpace X]
    [T0Space X] {D : Set X} (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D) :
    IsIrreducible D := by
  refine ⟨hDne, fun U V hU hV ⟨x, hxD, hxU⟩ ⟨y, hyD, hyV⟩ ↦ ?_⟩
  obtain ⟨z, hzD, hxz, hyz⟩ := hDdir x hxD y hyD
  have hzx : z ⤳ x := hxz
  have hzy : z ⤳ y := hyz
  exact ⟨z, hzD, hzx.mem_open hU hxU, hzy.mem_open hV hyV⟩

private lemma isLUB_of_isGenericPoint_closure {X : Type*} [TopologicalSpace X] [T0Space X]
    {D : Set X} {u : X} (hu : IsGenericPoint u (closure D)) : IsLUB D u := by
  have hIic : Iic u = closure D := by
    rw [← closure_singleton_eq_Iic u, hu.def]
  refine ⟨fun d hd ↦ ?_, fun b hb ↦ ?_⟩
  · change d ∈ Iic u
    rw [hIic]
    exact subset_closure hd
  · have hDsub : D ⊆ closure ({b} : Set X) := by
      rw [closure_singleton_eq_Iic b]
      exact fun d hd ↦ hb hd
    have hcl_sub : Iic u ⊆ Iic b := by
      rw [hIic, ← closure_singleton_eq_Iic b]
      exact closure_minimal hDsub isClosed_closure
    exact hcl_sub (mem_Iic.mpr le_rfl)

/-- Every sober topological space (`[QuasiSober X] [T0Space X]`) is directed-complete with respect
to its specialization order `specializationOrder X`. -/
theorem quasiSober_isDirectedComplete {X : Type*} [TopologicalSpace X] [QuasiSober X] [T0Space X] :
    @Order.IsDirectedComplete X (specializationOrder X).toPreorder := by
  rw [Order.isDirectedComplete_iff]
  intro D hDne hDdir
  have hDirr : IsIrreducible D := isIrreducible_of_directedOn_specialization hDne hDdir
  obtain ⟨u, hu⟩ := QuasiSober.sober hDirr.closure isClosed_closure
  exact ⟨u, isLUB_of_isGenericPoint_closure hu⟩

/-- Every open subset of a sober space is Scott-open with respect to `specializationOrder X`. -/
theorem IsOpen.isScottOpen_of_quasiSober {X : Type*} [TopologicalSpace X] [QuasiSober X]
    [T0Space X] {U : Set X} (hU : IsOpen U) :
    @IsOpen X (@Topology.scott X Set.univ (specializationOrder X).toPreorder) U := by
  have hUup : @IsUpperSet X (specializationOrder X).toLE U := hU.stableUnderGeneralization
  have hUinacc : @DirSupInacc X (specializationOrder X).toPreorder U := by
    intro D hDne hDdir u hDlub huU
    have hDirr : IsIrreducible D := isIrreducible_of_directedOn_specialization hDne hDdir
    obtain ⟨v, hv⟩ := QuasiSober.sober hDirr.closure isClosed_closure
    have huv : u = v := hDlub.unique (isLUB_of_isGenericPoint_closure hv)
    have hu_cl : u ∈ closure D := by
      rw [huv, ← hv.def]
      exact subset_closure (mem_singleton v)
    exact inter_comm U D ▸ mem_closure_iff.mp hu_cl U hU huU
  rw [@isOpen_scott_univ_iff_preorder X (specializationOrder X).toPreorder U]
  exact ⟨hUup, hUinacc⟩

/-- Every closed subset of a sober space is closed under nonempty directed suprema in
`specializationOrder X`. -/
theorem IsClosed.dirSupClosed_of_quasiSober {X : Type*} [TopologicalSpace X] [QuasiSober X]
    [T0Space X] {C : Set X} (hC : IsClosed C) :
    @DirSupClosed X (specializationOrder X).toPreorder C := by
  have hUscott := hC.isOpen_compl.isScottOpen_of_quasiSober
  rw [@isOpen_scott_univ_iff_preorder X (specializationOrder X).toPreorder Cᶜ] at hUscott
  exact dirSupInacc_compl.mp hUscott.2

/-- Every closed subset `C` of a sober space equals the lower closure of its maximal elements in
`specializationOrder X`. -/
theorem IsClosed.eq_lowerClosure_maximals_of_quasiSober {X : Type*} [TopologicalSpace X]
    [QuasiSober X] [T0Space X] {C : Set X} (hC : IsClosed C) :
    ((@lowerClosure X (specializationOrder X).toPreorder
      {m : X | @Maximal X (specializationOrder X).toLE (· ∈ C) m}) : Set X) = C := by
  refine Subset.antisymm ?_ fun x hxC ↦ ?_
  · rintro x ⟨m, hm, hxm⟩
    exact hC.stableUnderSpecialization hxm hm.prop
  · have hchain : ∀ c ⊆ C, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ C, ∀ z ∈ c, z ≤ ub := by
      intro c hcC hc_chain y hyc
      have _ : @Order.IsDirectedComplete X (specializationOrder X).toPreorder :=
        quasiSober_isDirectedComplete
      obtain ⟨ub, hub⟩ := Order.IsDirectedComplete.exists_isLUB ⟨y, hyc⟩ hc_chain.directedOn
      exact ⟨ub, hC.dirSupClosed_of_quasiSober hcC ⟨y, hyc⟩ hc_chain.directedOn hub,
        fun z hzc ↦ hub.1 hzc⟩
    obtain ⟨m, hxm, hm⟩ := zorn_le_nonempty₀ C hchain x hxC
    exact ⟨m, hm, hxm⟩

/-- On any $T_0$ space `X`, the topology of `X` refines (is finer than or equal to) the upper
topology generated by `(Set.Iic a)ᶜ` in `specializationOrder X`. -/
theorem upper_le_of_t0Space {X : Type*} [TopologicalSpace X] [T0Space X] :
    ‹TopologicalSpace X› ≤ @Topology.upper X (specializationOrder X).toPreorder := by
  rw [Topology.upper]
  refine le_generateFrom ?_
  rintro _ ⟨a, rfl⟩
  rw [← closure_singleton_eq_Iic a]
  exact isClosed_closure.isOpen_compl

end MonotoneConvergence

/-- On any $T_1$ space `X`, the specialization order `specializationOrder X` is discrete. -/
theorem specializationOrder_eq_discrete_of_t1Space {X : Type*} [TopologicalSpace X] [T1Space X] :
    ∀ x y : X, (specializationOrder X).le x y ↔ x = y := by
  intro x y
  change y ⤳ x ↔ x = y
  rw [specializes_iff_mem_closure, isClosed_singleton.closure_eq, mem_singleton_iff]

/-! ### 2. Core-Compactness of Dcpos and Scott Products -/

namespace IsScott

private lemma isOpen_scott_prod_le_prod_scott {S L : Type*} [Preorder S] [Preorder L] :
    Topology.scott (S × L) Set.univ ≤
      @instTopologicalSpaceProd S L (Topology.scott S Set.univ) (Topology.scott L Set.univ) := by
  intro W hW
  let tS : TopologicalSpace S := Topology.scott S Set.univ
  let tL : TopologicalSpace L := Topology.scott L Set.univ
  rw [isOpen_scott_univ_iff_preorder]
  refine ⟨?_, ?_⟩
  · rintro ⟨s₁, x₁⟩ ⟨s₂, x₂⟩ ⟨hs, hx⟩ h1W
    obtain ⟨U, V, hUo, hVo, hs₁U, hx₁V, hUV⟩ :=
      (@isOpen_prod_iff S L tS tL W).mp hW s₁ x₁ h1W
    exact hUV ⟨isUpperSet_scott_univ hUo hs hs₁U, isUpperSet_scott_univ hVo hx hx₁V⟩
  · intro D hDne hDdir p hDlub hpW
    obtain ⟨U, V, hUo, hVo, hpU, hpV, hUV⟩ :=
      (@isOpen_prod_iff S L tS tL W).mp hW p.1 p.2 hpW
    have hUboth := isOpen_scott_univ_iff_preorder.mp hUo
    have hVboth := isOpen_scott_univ_iff_preorder.mp hVo
    have hD₁lub : IsLUB (Prod.fst '' D) p.1 := by
      refine ⟨?_, fun b hb ↦ ?_⟩
      · rintro _ ⟨d, hd, rfl⟩
        exact (hDlub.1 hd).1
      · have hub : (b, p.2) ∈ upperBounds D := fun d hd ↦
          ⟨hb ⟨d, hd, rfl⟩, (hDlub.1 hd).2⟩
        exact (hDlub.2 hub).1
    have hD₂lub : IsLUB (Prod.snd '' D) p.2 := by
      refine ⟨?_, fun b hb ↦ ?_⟩
      · rintro _ ⟨d, hd, rfl⟩
        exact (hDlub.1 hd).2
      · have hub : (p.1, b) ∈ upperBounds D := fun d hd ↦
          ⟨(hDlub.1 hd).1, hb ⟨d, hd, rfl⟩⟩
        exact (hDlub.2 hub).2
    obtain ⟨_, ⟨d₁, hd₁, rfl⟩, hd₁U⟩ := hUboth.2 (hDne.image Prod.fst)
      (directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h.1)) hD₁lub hpU
    obtain ⟨_, ⟨d₂, hd₂, rfl⟩, hd₂V⟩ := hVboth.2 (hDne.image Prod.snd)
      (directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h.2)) hD₂lub hpV
    obtain ⟨d₃, hd₃, h13, h23⟩ := hDdir d₁ hd₁ d₂ hd₂
    exact ⟨d₃, hd₃, hUV ⟨hUboth.1 h13.1 hd₁U, hVboth.1 h23.2 hd₂V⟩⟩

private def scottSlice {S L : Type*} [Preorder S] [Preorder L] {W : Set (S × L)}
    (hW : IsOpen[Topology.scott (S × L) Set.univ] W) (s : S) :
    TopologicalSpace.Opens (Topology.WithScott L) where
  carrier := WithScott.ofScott ⁻¹' {y : L | (s, y) ∈ W}
  is_open' := by
    change IsOpen[Topology.scott L Set.univ] {y : L | (s, y) ∈ W}
    have hWboth := isOpen_scott_univ_iff_preorder.mp hW
    rw [isOpen_scott_univ_iff_preorder]
    refine ⟨fun y₁ y₂ hy hsy₁ ↦ hWboth.1 (Prod.mk_le_mk.mpr ⟨le_rfl, hy⟩) hsy₁,
      fun D hDne hDdir y hDlub hsy ↦ ?_⟩
    have hD'lub : IsLUB ((fun z : L ↦ (s, z)) '' D) (s, y) := by
      refine ⟨?_, fun ⟨b₁, b₂⟩ hb ↦ ?_⟩
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨le_rfl, hDlub.1 hz⟩
      · refine ⟨?_, hDlub.2 fun z hz ↦ (hb ⟨z, hz, rfl⟩).2⟩
        obtain ⟨z₀, hz₀⟩ := hDne
        exact (hb ⟨z₀, hz₀, rfl⟩).1
    obtain ⟨_, ⟨z, hzD, rfl⟩, hszW⟩ := hWboth.2 (hDne.image _)
      (directedOn_image.mpr (hDdir.mono fun _ _ h ↦ ⟨le_rfl, h⟩)) hD'lub hsy
    exact ⟨z, hzD, hszW⟩

private lemma scott_prod_eq_of_coreCompactSpace_withScott {S L : Type*} [Preorder S] [Preorder L]
    [PaperLib.CoreCompactSpace (Topology.WithScott L)] :
    Topology.scott (S × L) Set.univ =
      @instTopologicalSpaceProd S L (Topology.scott S Set.univ) (Topology.scott L Set.univ) := by
  refine le_antisymm isOpen_scott_prod_le_prod_scott fun W hW ↦ ?_
  let tS : TopologicalSpace S := Topology.scott S Set.univ
  let tL : TopologicalSpace L := Topology.scott L Set.univ
  have hWboth := isOpen_scott_univ_iff_preorder.mp hW
  rw [@isOpen_prod_iff S L tS tL W]
  intro s₀ x₀ hs₀x₀
  obtain ⟨V, hx₀V, hVV₀⟩ :=
    PaperLib.CoreCompactSpace.exists_wayBelow_mem (U := scottSlice hW s₀)
      (x := WithScott.toScott x₀) hs₀x₀
  let U : Set S := {s : S | Order.WayBelow V (scottSlice hW s)}
  let V₀ : Set L := WithScott.ofScott ⁻¹' (V : Set (Topology.WithScott L))
  have hUopen : IsOpen[Topology.scott S Set.univ] U := by
    rw [isOpen_scott_univ_iff_preorder]
    refine ⟨fun s₁ s₂ hs hs₁ ↦ hs₁.mono le_rfl fun y hyV ↦
        hWboth.1 (Prod.mk_le_mk.mpr ⟨hs, le_rfl⟩) hyV,
      fun D hDne hDdir s hDlub hsU ↦ ?_⟩
    obtain ⟨V₁, hVV₁, hV₁s⟩ := (show Order.WayBelow V (scottSlice hW s) from hsU).exists_between
    let ℱ : Set (TopologicalSpace.Opens (Topology.WithScott L)) := (scottSlice hW) '' D
    have hℱdir : DirectedOn (· ≤ ·) ℱ := by
      rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
      obtain ⟨d₃, hd₃, h13, h23⟩ := hDdir d₁ hd₁ d₂ hd₂
      exact ⟨scottSlice hW d₃, ⟨d₃, hd₃, rfl⟩,
        fun y hy ↦ hWboth.1 (Prod.mk_le_mk.mpr ⟨h13, le_rfl⟩) hy,
        fun y hy ↦ hWboth.1 (Prod.mk_le_mk.mpr ⟨h23, le_rfl⟩) hy⟩
    have hVs_sup : scottSlice hW s ≤ sSup ℱ := by
      intro y hsy
      have hD'lub : IsLUB ((fun d : S ↦ (d, WithScott.ofScott y)) '' D)
          (s, WithScott.ofScott y) := by
        refine ⟨?_, fun ⟨b₁, b₂⟩ hb ↦ ?_⟩
        · rintro _ ⟨d, hd, rfl⟩
          exact ⟨hDlub.1 hd, le_rfl⟩
        · refine ⟨hDlub.2 fun d hd ↦ (hb ⟨d, hd, rfl⟩).1, ?_⟩
          obtain ⟨d₀, hd₀⟩ := hDne
          exact (hb ⟨d₀, hd₀, rfl⟩).2
      obtain ⟨_, ⟨d, hdD, rfl⟩, hdyW⟩ := hWboth.2 (hDne.image _)
        (directedOn_image.mpr (hDdir.mono fun _ _ h ↦ ⟨h, le_rfl⟩)) hD'lub hsy
      exact Opens.mem_sSup.mpr ⟨scottSlice hW d, ⟨d, hdD, rfl⟩, hdyW⟩
    obtain ⟨_, ⟨d, hdD, rfl⟩, hV₁d⟩ :=
      Order.wayBelow_iff_sSup.mp hV₁s (hDne.image _) hℱdir hVs_sup
    exact ⟨d, hdD, hVV₁.mono le_rfl hV₁d⟩
  refine ⟨U, V₀, hUopen, V.isOpen, hVV₀, hx₀V, ?_⟩
  rintro ⟨s, y⟩ ⟨hsU, hyV₀⟩
  exact hsU.le_of_preorder hyV₀

private lemma coreCompactSpace_withScott_of_opens_prod_eq {L : Type u} [PartialOrder L]
    (heq : Topology.scott (TopologicalSpace.Opens (Topology.WithScott L) × L) Set.univ =
      @instTopologicalSpaceProd _ _
        (Topology.scott (TopologicalSpace.Opens (Topology.WithScott L)) Set.univ)
        (Topology.scott L Set.univ)) :
    PaperLib.CoreCompactSpace (Topology.WithScott L) := by
  let Ω := TopologicalSpace.Opens (Topology.WithScott L)
  let tΩ : TopologicalSpace Ω := Topology.scott Ω Set.univ
  let tL : TopologicalSpace L := Topology.scott L Set.univ
  let E : Set (Ω × L) := {p : Ω × L | WithScott.toScott p.2 ∈ p.1}
  have hE_scott : IsOpen[Topology.scott (Ω × L) Set.univ] E := by
    rw [isOpen_scott_univ_iff_preorder]
    refine ⟨?_, ?_⟩
    · rintro ⟨V₁, y₁⟩ ⟨V₂, y₂⟩ ⟨hV, hy⟩ hy₁V₁
      have hV₁up : IsUpperSet (V₁ : Set (Topology.WithScott L)) :=
        Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) V₁.isOpen
      exact hV (hV₁up hy hy₁V₁)
    · intro D hDne hDdir p hDlub hpE
      have hD₁lub : IsLUB (Prod.fst '' D) p.1 := by
        refine ⟨?_, fun B hB ↦ ?_⟩
        · rintro _ ⟨d, hd, rfl⟩
          exact (hDlub.1 hd).1
        · have hub : (B, p.2) ∈ upperBounds D := fun d hd ↦
            ⟨hB ⟨d, hd, rfl⟩, (hDlub.1 hd).2⟩
          exact (hDlub.2 hub).1
      have hp₁_sup : p.1 = sSup (Prod.fst '' D) := hD₁lub.sSup_eq.symm
      have hp_mem_sup : WithScott.toScott p.2 ∈ sSup (Prod.fst '' D) := by
        rwa [← hp₁_sup]
      obtain ⟨_, ⟨d₁, hd₁, rfl⟩, hp₂_d₁⟩ := Opens.mem_sSup.mp hp_mem_sup
      have hD₂lub : IsLUB (Prod.snd '' D) p.2 := by
        refine ⟨?_, fun b hb ↦ ?_⟩
        · rintro _ ⟨d, hd, rfl⟩
          exact (hDlub.1 hd).2
        · have hub : (p.1, b) ∈ upperBounds D := fun d hd ↦
            ⟨(hDlub.1 hd).1, hb ⟨d, hd, rfl⟩⟩
          exact (hDlub.2 hub).2
      have hd₁_inacc : DirSupInacc (d₁.1 : Set (Topology.WithScott L)) :=
        dirSupInaccOn_univ.mp
          ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).mp
            d₁.1.isOpen).2
      obtain ⟨_, ⟨d₂, hd₂, rfl⟩, hd₂_d₁⟩ := hd₁_inacc (hDne.image Prod.snd)
        (directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h.2)) hD₂lub hp₂_d₁
      obtain ⟨d₃, hd₃, h13, h23⟩ := hDdir d₁ hd₁ d₂ hd₂
      have hd₁up : IsUpperSet (d₁.1 : Set (Topology.WithScott L)) :=
        Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) d₁.1.isOpen
      exact ⟨d₃, hd₃, h13.1 (hd₁up h23.2 hd₂_d₁)⟩
  have hE_prod : @IsOpen (Ω × L) (@instTopologicalSpaceProd Ω L tΩ tL) E := by
    rwa [← heq]
  rw [PaperLib.coreCompactSpace_iff_forall_eq_sSup_wayBelow]
  intro U
  refine le_antisymm (fun x₀ hx₀U ↦ ?_) (sSup_le fun _ hV ↦ hV.le)
  obtain ⟨ℋ, V₀, hℋo, hV₀o, hUℋ, hx₀V₀, hprod⟩ :=
    (@isOpen_prod_iff Ω L tΩ tL E).mp hE_prod U (WithScott.ofScott x₀) hx₀U
  let V : Ω := ⟨WithScott.ofScott ⁻¹' V₀, hV₀o⟩
  have hVU : Order.WayBelow V U := by
    rw [Order.wayBelow_iff_sSup]
    intro D hDne hDdir hUD
    have hℋboth := isOpen_scott_univ_iff_preorder.mp hℋo
    obtain ⟨W, hWD, hWℋ⟩ := hℋboth.2 hDne hDdir (isLUB_sSup D) (hℋboth.1 hUD hUℋ)
    exact ⟨W, hWD, fun y hyV ↦ hprod (Set.mk_mem_prod hWℋ (show WithScott.ofScott y ∈ V₀ from hyV))⟩
  exact Opens.mem_sSup.mpr ⟨V, hVU, hx₀V₀⟩

/-- **Jia's Core-Compact Scott Product Theorem**: for a partial order `L : Type u`, the following
four conditions are equivalent:
1. `Topology.WithScott L` is core-compact (`PaperLib.CoreCompactSpace (Topology.WithScott L)`);
2. for every directed-complete poset `S : Type u`, the Scott topology on `S × L` coincides with
   the product of the Scott topologies on `S` and `L`;
3. for every complete lattice `S : Type u`, the Scott topology on `S × L` coincides with the
   product of the Scott topologies on `S` and `L`;
4. for `S = TopologicalSpace.Opens (Topology.WithScott L)`, the Scott topology on `S × L`
   coincides with the product of the Scott topologies on `S` and `L`. -/
theorem isContinuousPreorder_opens_tfae {L : Type u} [PartialOrder L] :
    List.TFAE [
      PaperLib.CoreCompactSpace (Topology.WithScott L),
      ∀ (S : Type u) [PartialOrder S] [Order.IsDirectedComplete S],
        Topology.scott (S × L) Set.univ =
          @instTopologicalSpaceProd S L (Topology.scott S Set.univ) (Topology.scott L Set.univ),
      ∀ (S : Type u) [CompleteLattice S],
        Topology.scott (S × L) Set.univ =
          @instTopologicalSpaceProd S L (Topology.scott S Set.univ) (Topology.scott L Set.univ),
      Topology.scott (TopologicalSpace.Opens (Topology.WithScott L) × L) Set.univ =
        @instTopologicalSpaceProd _ _
          (Topology.scott (TopologicalSpace.Opens (Topology.WithScott L)) Set.univ)
          (Topology.scott L Set.univ)
    ] := by
  tfae_have 1 → 2 := fun _ _ _ _ ↦ scott_prod_eq_of_coreCompactSpace_withScott
  tfae_have 2 → 3 := fun h S _ ↦ h S
  tfae_have 3 → 4 := fun h ↦ h (TopologicalSpace.Opens (Topology.WithScott L))
  tfae_have 4 → 1 := coreCompactSpace_withScott_of_opens_prod_eq
  tfae_finish

end IsScott

/-! ### 3. Non-Vacuity Witness -/

namespace WithScott

/-- Non-vacuity witness: `Topology.WithScott Bool` is core-compact. -/
theorem coreCompactSpace_bool : PaperLib.CoreCompactSpace (WithScott Bool) := by
  let : Finite (WithScott Bool) := Finite.of_equiv Bool WithScott.ofScott.symm
  exact inferInstance

end WithScott

end Topology
