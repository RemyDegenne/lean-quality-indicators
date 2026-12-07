module

/- Source paper attribution (adapted work):
   Adapted from: William Cocke and Ryan McCulloch,
   "Central Products and the Chermak–Delgado Lattice", arXiv:2206.12758,
   https://arxiv.org/abs/2206.12758 (DOI: https://doi.org/10.1016/j.jpaa.2024.107769).
   Copyright (c) 2022–2024 William Cocke and Ryan McCulloch, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2206_12758.CentralProductMeasure

/-!
# Intervals in Chermak–Delgado Lattices via Central Products

Formalization of Section 3 of William Cocke and Ryan McCulloch,
*Central Products and the Chermak–Delgado Lattice* (`arXiv:2206.12758`), applying central-product
factorizations to describe Chermak–Delgado lattices of subgroups as intervals in the ambient
Chermak–Delgado lattice.

- **Chermak–Delgado intervals and embedded lattices**: for subgroups $H, K \le G$, the interval
  $[H : K]_{\mathcal{CD}(G)}$ (`Subgroup.chermakDelgadoIcc`) and the embedded Chermak–Delgado
  lattice of a subgroup $H \le G$ inside $\mathcal{L}(G)$ (`Subgroup.chermakDelgadoSet`),
  together with the cardinality-5 interval witness for $Q_8$.
- **Centralizer-product intervals**: for any Chermak–Delgado subgroup $H \in \mathcal{CD}(G)$,
  $Z(H \sqcup C_G(H)) = Z(H)$, every $X \in [Z(H), H \sqcup C_G(H)]$ satisfies
  $C_G(X) = C_{H \sqcup C_G(H)}(X)$, and
  $\mathcal{CD}(H \sqcup C_G(H)) = [Z(H) : H \sqcup C_G(H)]_{\mathcal{CD}(G)}$.
- **Chermak–Delgado lattices of Chermak–Delgado subgroups and non-realizability of $A_4$**:
  for every $H \in \mathcal{CD}(G)$, $\mathcal{CD}(H) = [Z(H) : H]_{\mathcal{CD}(G)}$ and in
  particular $H \in \mathcal{CD}(H)$; consequently, no subgroup isomorphic to $A_4$ can belong
  to $\mathcal{CD}(G)$ for any finite group $G$.
- **Hereditariness of full Chermak–Delgado lattices**: if $G$ is a finite group satisfying
  $\mathcal{CD}(G) = [Z(G) : G]_{\mathcal{L}(G)}$, then every subgroup $H \le G$ satisfies
  $\mathcal{CD}(H) = [Z(H) : H]_{\mathcal{L}(G)}$.

## Main declarations

All declarations in this module live inside `namespace Papers.arxiv_2206_12758`:

- **Interval and embedded-lattice API**:
  `chermakDelgadoIcc`, `chermakDelgadoIcc_def`,
  `mem_chermakDelgadoIcc_iff`, `chermakDelgadoSet`,
  `chermakDelgadoSet_def`, `mem_chermakDelgadoSet_iff`,
  `natCard_chermakDelgadoIcc_center_top_quaternionGroup_two`.
- **Centralizer-product interval**:
  `center_sup_centralizer_eq_of_isChermakDelgado`,
  `centralizer_eq_inf_sup_centralizer_of_isChermakDelgado`,
  `chermakDelgadoMeasure_subgroupOf_sup_centralizer`,
  `maxChermakDelgadoMeasure_sup_centralizer_of_isChermakDelgado`,
  `chermakDelgadoSet_sup_centralizer`,
  `isChermakDelgado_subgroupOf_sup_centralizer_iff`.
- **Chermak–Delgado lattices of Chermak–Delgado subgroups and $A_4$**:
  `chermakDelgadoSet_of_isChermakDelgado`,
  `isChermakDelgado_subgroupOf_iff_of_isChermakDelgado`,
  `IsChermakDelgado.top_isChermakDelgado`,
  `not_isChermakDelgado_of_mulEquiv_alternatingGroup_fin_four`.
- **Subgroups of groups with full Chermak–Delgado lattice**:
  `chermakDelgadoSet_eq_Icc_of_full`,
  `chermakDelgado_subgroup_eq_Icc_of_full`,
  `isChermakDelgado_subgroupOf_iff_center_le_of_full`.

## Source correspondence

- `updates.tex`:
  - Section 3 interval notation $[H : K]_{\mathcal{C}}$ and $Q_8$ interval remark:
    `chermakDelgadoIcc`, `chermakDelgadoIcc_def`,
    `mem_chermakDelgadoIcc_iff`, `chermakDelgadoSet`,
    `chermakDelgadoSet_def`, `mem_chermakDelgadoSet_iff`,
    `natCard_chermakDelgadoIcc_center_top_quaternionGroup_two`
    (reusing `Subgroup.natCard_Icc_center_top_quaternionGroup_two`).
  - :
    `center_sup_centralizer_eq_of_isChermakDelgado`,
    `centralizer_eq_inf_sup_centralizer_of_isChermakDelgado`,
    `chermakDelgadoMeasure_subgroupOf_sup_centralizer`,
    `maxChermakDelgadoMeasure_sup_centralizer_of_isChermakDelgado`,
    `chermakDelgadoSet_sup_centralizer`,
    `isChermakDelgado_subgroupOf_sup_centralizer_iff`.
  - :
    `chermakDelgadoSet_of_isChermakDelgado`,
    `isChermakDelgado_subgroupOf_iff_of_isChermakDelgado`,
    `IsChermakDelgado.top_isChermakDelgado`.
  - Section 3 $A_4$ non-membership remark:
    `not_isChermakDelgado_of_mulEquiv_alternatingGroup_fin_four`.
  - :
    `chermakDelgadoSet_eq_Icc_of_full`,
    `chermakDelgado_subgroup_eq_Icc_of_full`,
    `isChermakDelgado_subgroupOf_iff_center_le_of_full`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2206_12758

open Subgroup

private lemma map_subtype_le_self {G : Type*} [Group G] {A : Subgroup G} (X : Subgroup A) :
    X.map A.subtype ≤ A :=
  fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2

private lemma subgroupOf_map_subtype_eq {G : Type*} [Group G] {A : Subgroup G} (X : Subgroup A) :
    (X.map A.subtype).subgroupOf A = X := by
  ext ⟨a, ha⟩
  simp only [mem_subgroupOf, mem_map, coe_subtype, Subtype.exists]
  exact ⟨fun ⟨x, hxA, hxX, hxa⟩ ↦ by subst hxa; exact hxX, fun hx ↦ ⟨a, ha, hx, rfl⟩⟩

private lemma map_subtype_subgroupOf_eq {G : Type*} [Group G] {A H : Subgroup G} (hHA : H ≤ A) :
    (H.subgroupOf A).map A.subtype = H := by
  ext x
  simp only [mem_map, mem_subgroupOf, coe_subtype, Subtype.exists]
  exact ⟨fun ⟨y, _, hyH, hyx⟩ ↦ hyx ▸ hyH, fun hx ↦ ⟨x, hHA hx, hx, rfl⟩⟩

private lemma map_subtype_subtype_eq {G : Type*} [Group G] {A B : Subgroup G} (hAB : A ≤ B)
    (X : Subgroup (A.subgroupOf B)) :
    (X.map (A.subgroupOf B).subtype).map B.subtype =
      (X.map (subgroupOfEquivOfLe hAB).toMonoidHom).map A.subtype := by
  ext g
  simp only [mem_map, coe_subtype]
  constructor
  · rintro ⟨b, ⟨a, haX, rfl⟩, rfl⟩
    exact ⟨⟨a.1.1, a.2⟩, ⟨a, haX, rfl⟩, rfl⟩
  · rintro ⟨a, ⟨x, hxX, hx⟩, rfl⟩
    have hval : (x.1 : G) = a.1 := congrArg Subtype.val hx
    exact ⟨x.1, ⟨x, hxX, rfl⟩, hval⟩

private lemma map_subgroupOfEquivOfLe_subgroupOf {G : Type*} [Group G] {X H P : Subgroup G}
    (hHP : H ≤ P) :
    ((X.subgroupOf P).subgroupOf (H.subgroupOf P)).map (subgroupOfEquivOfLe hHP) =
      X.subgroupOf H := by
  ext ⟨h, hh⟩
  simp only [mem_map, mem_subgroupOf]
  constructor
  · rintro ⟨⟨⟨x, _⟩, _⟩, hxX, hEq⟩
    have hval : x = h := congrArg Subtype.val hEq
    exact hval ▸ hxX
  · intro hhX
    exact ⟨⟨⟨h, hHP hh⟩, hh⟩, hhX, rfl⟩

private lemma center_subgroupOf_eq_map {G : Type*} [Group G] {A B : Subgroup G} (hAB : A ≤ B) :
    ((center (A.subgroupOf B)).map (A.subgroupOf B).subtype).map B.subtype =
      (center A).map A.subtype := by
  rw [map_subtype_subtype_eq hAB]
  have hcenter :
      (center (A.subgroupOf B)).map (subgroupOfEquivOfLe hAB).toMonoidHom = center A := by
    ext a
    simp only [mem_map, mem_center_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩ y
      have h := congrArg (subgroupOfEquivOfLe hAB)
        (hx ((subgroupOfEquivOfLe hAB).symm y))
      simpa using h
    · intro ha
      refine ⟨(subgroupOfEquivOfLe hAB).symm a, fun y ↦ ?_, by simp⟩
      exact (subgroupOfEquivOfLe hAB).injective (by simpa using ha (subgroupOfEquivOfLe hAB y))
  rw [hcenter]

/-! ### 1. Chermak–Delgado Intervals and Embedded Lattices -/

section IntervalAPI

variable {G : Type*} [Group G] [Finite G]

/-- The interval $[H : K]_{\mathcal{CD}(G)} = \{ X \in \mathcal{CD}(G) \mid H \le X \le K \}$ in
the Chermak–Delgado lattice of a finite group $G$. -/
def chermakDelgadoIcc (H K : Subgroup G) : Set (Subgroup G) :=
  {X : Subgroup G | X.IsChermakDelgado ∧ H ≤ X ∧ X ≤ K}

/-- Definitional expansion of `chermakDelgadoIcc`. -/
theorem chermakDelgadoIcc_def (H K : Subgroup G) :
    chermakDelgadoIcc H K = {X : Subgroup G | X.IsChermakDelgado ∧ H ≤ X ∧ X ≤ K} := rfl

/-- Membership characterization for `chermakDelgadoIcc`. -/
@[simp, grind =]
theorem mem_chermakDelgadoIcc_iff {H K X : Subgroup G} :
    X ∈ chermakDelgadoIcc H K ↔ X.IsChermakDelgado ∧ H ≤ X ∧ X ≤ K := Iff.rfl

/-- The Chermak–Delgado lattice $\mathcal{CD}(H)$ of a subgroup $H \le G$, embedded as a set of
subgroups of the ambient group $G$ via `H.subtype`. -/
def chermakDelgadoSet (H : Subgroup G) : Set (Subgroup G) :=
  (fun Y : Subgroup H ↦ Y.map H.subtype) '' {Y : Subgroup H | Y.IsChermakDelgado}

/-- Definitional expansion of `chermakDelgadoSet`. -/
theorem chermakDelgadoSet_def (H : Subgroup G) :
    chermakDelgadoSet H =
      (fun Y : Subgroup H ↦ Y.map H.subtype) '' {Y : Subgroup H | Y.IsChermakDelgado} := rfl

/-- A subgroup $X \le G$ belongs to `chermakDelgadoSet H` if and only if $X \le H$ and
$X \in \mathcal{CD}(H)$. -/
@[simp, grind =]
theorem mem_chermakDelgadoSet_iff {H X : Subgroup G} :
    X ∈ chermakDelgadoSet H ↔ X ≤ H ∧ (X.subgroupOf H).IsChermakDelgado := by
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨map_subtype_le_self Y, by rwa [subgroupOf_map_subtype_eq Y]⟩
  · rintro ⟨hXH, hX⟩
    exact ⟨X.subgroupOf H, hX, map_subtype_subgroupOf_eq hXH⟩

/-- In the quaternion group $Q_8$, the Chermak–Delgado interval $[Z(Q_8) : Q_8]_{\mathcal{CD}(Q_8)}$
coincides with the full subgroup interval $[Z(Q_8), Q_8]$ and has cardinality $5$. -/
theorem natCard_chermakDelgadoIcc_center_top_quaternionGroup_two :
    Nat.card (chermakDelgadoIcc (center (QuaternionGroup 2)) ⊤) = 5 := by
  have heq : chermakDelgadoIcc (center (QuaternionGroup 2)) ⊤ =
      Set.Icc (center (QuaternionGroup 2)) ⊤ := by
    ext X
    simp only [mem_chermakDelgadoIcc_iff, Set.mem_Icc, isChermakDelgado_quaternionGroup_two_iff,
      and_self_left]
  rw [heq]
  exact natCard_Icc_center_top_quaternionGroup_two

end IntervalAPI

/-! ### 2. Chermak–Delgado Lattice of $H \sqcup C_G(H)$ -/

section CentralizerProductInterval

variable {G : Type*} [Group G] [Finite G]

/-- For a Chermak–Delgado subgroup $H \le G$, the center of $H \sqcup C_G(H)$ coincides with the
center of $H$ (both embedded in $G$). -/
theorem center_sup_centralizer_eq_of_isChermakDelgado {H : Subgroup G}
    (hH : H.IsChermakDelgado) :
    (center ↥(H ⊔ centralizer (H : Set G))).map (H ⊔ centralizer (H : Set G)).subtype =
      (center H).map H.subtype := by
  let P : Subgroup G := H ⊔ centralizer (H : Set G)
  have hcp : (H.subgroupOf P).IsCentralProduct ((centralizer (H : Set G)).subgroupOf P) :=
    isCentralProduct_subgroupOf_sup_centralizer H
  have hcenterP : (center P).map P.subtype =
      (center H).map H.subtype ⊔ (center (centralizer (H : Set G))).map
        (centralizer (H : Set G)).subtype := by
    rw [hcp.center_eq_sup, Subgroup.map_sup, center_subgroupOf_eq_map (le_sup_left : H ≤ P),
      center_subgroupOf_eq_map (le_sup_right : centralizer (H : Set G) ≤ P)]
  have hcenterC : (center (centralizer (H : Set G))).map (centralizer (H : Set G)).subtype =
      (center H).map H.subtype := by
    rw [map_center_subgroupOf, map_center_subgroupOf, hH.centralizer_centralizer, inf_comm]
  rw [hcenterP, hcenterC, sup_idem]

/-- If $H \in \mathcal{CD}(G)$ and $Z(H) \le X$, then $C_G(X) \le H \sqcup C_G(H)$, so
$C_G(X) = (H \sqcup C_G(H)) \sqcap C_G(X)$. -/
theorem centralizer_eq_inf_sup_centralizer_of_isChermakDelgado {H X : Subgroup G}
    (hH : H.IsChermakDelgado) (hZX : (center H).map H.subtype ≤ X) :
    centralizer (X : Set G) = (H ⊔ centralizer (H : Set G)) ⊓ centralizer (X : Set G) := by
  have hZ_eq : (center H).map H.subtype = H ⊓ centralizer (H : Set G) := map_center_subgroupOf H
  have hC_sup : centralizer ((H ⊔ centralizer (H : Set G) : Subgroup G) : Set G) =
      H ⊓ centralizer (H : Set G) := by
    rw [centralizer_sup, hH.centralizer_centralizer, inf_comm]
  have hC_inf : centralizer ((H ⊓ centralizer (H : Set G) : Subgroup G) : Set G) =
      H ⊔ centralizer (H : Set G) := by
    rw [← hC_sup]
    exact (hH.sup hH.centralizer).centralizer_centralizer
  have hCX_le : centralizer (X : Set G) ≤ H ⊔ centralizer (H : Set G) :=
    (centralizer_le (hZ_eq ▸ hZX)).trans hC_inf.le
  exact (inf_eq_right.mpr hCX_le).symm

/-- If $H \in \mathcal{CD}(G)$ and $Z(H) \le X \le H \sqcup C_G(H)$, then the Chermak–Delgado
measure of $X$ inside $H \sqcup C_G(H)$ equals its Chermak–Delgado measure inside $G$. -/
theorem chermakDelgadoMeasure_subgroupOf_sup_centralizer {H X : Subgroup G}
    (hH : H.IsChermakDelgado) (hZX : (center H).map H.subtype ≤ X)
    (hX : X ≤ H ⊔ centralizer (H : Set G)) :
    (X.subgroupOf (H ⊔ centralizer (H : Set G))).chermakDelgadoMeasure =
      X.chermakDelgadoMeasure := by
  rw [chermakDelgadoMeasure_subgroupOf hX, chermakDelgadoMeasure_def,
    ← centralizer_eq_inf_sup_centralizer_of_isChermakDelgado hH hZX]

/-- For every Chermak–Delgado subgroup $H \le G$, the maximum Chermak–Delgado measure of
$H \sqcup C_G(H)$ equals the maximum Chermak–Delgado measure of $G$. -/
theorem maxChermakDelgadoMeasure_sup_centralizer_of_isChermakDelgado {H : Subgroup G}
    (hH : H.IsChermakDelgado) :
    Group.maxChermakDelgadoMeasure ↥(H ⊔ centralizer (H : Set G)) =
      Group.maxChermakDelgadoMeasure G := by
  let P : Subgroup G := H ⊔ centralizer (H : Set G)
  refine le_antisymm ?_ ?_
  · obtain ⟨Y, hY⟩ := Group.exists_chermakDelgadoMeasure_eq_max P
    have hYP : Y.map P.subtype ≤ P := map_subtype_le_self Y
    have hle : Y.chermakDelgadoMeasure ≤ (Y.map P.subtype).chermakDelgadoMeasure := by
      have hY_eq : Y.chermakDelgadoMeasure =
          Nat.card ↥(Y.map P.subtype) *
            Nat.card ↥(P ⊓ centralizer ((Y.map P.subtype : Subgroup G) : Set G)) := by
        simpa [subgroupOf_map_subtype_eq Y] using chermakDelgadoMeasure_subgroupOf hYP
      rw [hY_eq, chermakDelgadoMeasure_def]
      exact Nat.mul_le_mul_left _
        (Nat.card_le_card_of_injective
          (inclusion (inf_le_right : P ⊓ centralizer ((Y.map P.subtype : Subgroup G) : Set G) ≤
            centralizer ((Y.map P.subtype : Subgroup G) : Set G)))
          (inclusion_injective _))
    exact hY ▸ hle.trans (Group.chermakDelgadoMeasure_le_max (Y.map P.subtype))
  · have hZH : (center H).map H.subtype ≤ H := map_subtype_le_self _
    rw [← isChermakDelgado_iff.mp hH,
      ← chermakDelgadoMeasure_subgroupOf_sup_centralizer hH hZH le_sup_left]
    exact Group.chermakDelgadoMeasure_le_max (H.subgroupOf P)

/-- For a finite group $G$ and $H \in \mathcal{CD}(G)$, the Chermak–Delgado lattice of
$H \sqcup C_G(H)$ equals the interval $[Z(H) : H \sqcup C_G(H)]_{\mathcal{CD}(G)}$. -/
theorem chermakDelgadoSet_sup_centralizer {H : Subgroup G} (hH : H.IsChermakDelgado) :
    chermakDelgadoSet (H ⊔ centralizer (H : Set G)) =
      chermakDelgadoIcc ((center H).map H.subtype) (H ⊔ centralizer (H : Set G)) := by
  let P : Subgroup G := H ⊔ centralizer (H : Set G)
  have hmax : Group.maxChermakDelgadoMeasure P = Group.maxChermakDelgadoMeasure G :=
    maxChermakDelgadoMeasure_sup_centralizer_of_isChermakDelgado hH
  have hcenter : (center P).map P.subtype = (center H).map H.subtype :=
    center_sup_centralizer_eq_of_isChermakDelgado hH
  ext X
  rw [mem_chermakDelgadoSet_iff, mem_chermakDelgadoIcc_iff]
  constructor
  · rintro ⟨hXP, hX_cd⟩
    have hZP : center P ≤ X.subgroupOf P :=
      (Group.center_le_chermakDelgadoMin P).trans (Group.chermakDelgadoMin_le hX_cd)
    have hZX : (center H).map H.subtype ≤ X := by
      rw [← hcenter, ← map_subtype_subgroupOf_eq hXP]
      exact map_mono hZP
    have hm : X.chermakDelgadoMeasure = Group.maxChermakDelgadoMeasure G := by
      rw [← chermakDelgadoMeasure_subgroupOf_sup_centralizer hH hZX hXP,
        isChermakDelgado_iff.mp hX_cd, hmax]
    exact ⟨hm, hZX, hXP⟩
  · rintro ⟨hX_cd, hZX, hXP⟩
    refine ⟨hXP, ?_⟩
    rw [isChermakDelgado_iff, chermakDelgadoMeasure_subgroupOf_sup_centralizer hH hZX hXP,
      isChermakDelgado_iff.mp hX_cd, hmax]

/-- Pointwise characterization of Chermak–Delgado subgroups of $H \sqcup C_G(H)$ when
$H \in \mathcal{CD}(G)$: for $X \le H \sqcup C_G(H)$,
$X \in \mathcal{CD}(H \sqcup C_G(H))$ if and only if $X \in \mathcal{CD}(G)$ and $Z(H) \le X$. -/
theorem isChermakDelgado_subgroupOf_sup_centralizer_iff {H X : Subgroup G}
    (hH : H.IsChermakDelgado) (hX : X ≤ H ⊔ centralizer (H : Set G)) :
    (X.subgroupOf (H ⊔ centralizer (H : Set G))).IsChermakDelgado ↔
      X.IsChermakDelgado ∧ (center H).map H.subtype ≤ X := by
  have hmem := Set.ext_iff.mp (chermakDelgadoSet_sup_centralizer hH) X
  simp only [mem_chermakDelgadoSet_iff, mem_chermakDelgadoIcc_iff, hX, true_and, and_true] at hmem
  exact hmem

end CentralizerProductInterval

/-! ### 3. Chermak–Delgado Lattices of Chermak–Delgado Subgroups and $A_4$ -/

section SubgroupsInCD

variable {G : Type*} [Group G] [Finite G]

/-- For a finite group $G$ and $H \in \mathcal{CD}(G)$, the Chermak–Delgado lattice of $H$ equals
the interval $[Z(H) : H]_{\mathcal{CD}(G)}$. -/
theorem chermakDelgadoSet_of_isChermakDelgado {H : Subgroup G} (hH : H.IsChermakDelgado) :
    chermakDelgadoSet H = chermakDelgadoIcc ((center H).map H.subtype) H := by
  let P : Subgroup G := H ⊔ centralizer (H : Set G)
  let A : Subgroup P := H.subgroupOf P
  let B : Subgroup P := (centralizer (H : Set G)).subgroupOf P
  have hcp : A.IsCentralProduct B := isCentralProduct_subgroupOf_sup_centralizer H
  have hinf_map : (A ⊓ B).map P.subtype = (center H).map H.subtype := by
    rw [map_center_subgroupOf H]
    ext g
    simp only [A, B, mem_map, mem_inf, mem_subgroupOf, coe_subtype, Subtype.exists]
    exact ⟨fun ⟨x, _, ⟨hxH, hxC⟩, hxg⟩ ↦ hxg ▸ ⟨hxH, hxC⟩,
      fun ⟨hgH, hgC⟩ ↦ ⟨g, mem_sup_left hgH, ⟨hgH, hgC⟩, rfl⟩⟩
  have hinf_eq : A ⊓ B = ((center H).map H.subtype).subgroupOf P := by
    rw [← hinf_map, subgroupOf_map_subtype_eq]
  ext X
  rw [mem_chermakDelgadoSet_iff, mem_chermakDelgadoIcc_iff]
  constructor
  · rintro ⟨hXH, hX_cd⟩
    have hZ_in_G : ((center H).map H.subtype).IsChermakDelgado := by
      rw [map_center_subgroupOf H]
      exact hH.inf hH.centralizer
    have hZ_le_P : (center H).map H.subtype ≤ P :=
      (map_subtype_le_self (center H)).trans le_sup_left
    have hZ_in_P : (((center H).map H.subtype).subgroupOf P).IsChermakDelgado :=
      (isChermakDelgado_subgroupOf_sup_centralizer_iff hH hZ_le_P).mpr ⟨hZ_in_G, le_rfl⟩
    have hZ_sup_eq : A ⊓ B ⊔ A ⊓ B = ((center H).map H.subtype).subgroupOf P := by
      rw [sup_idem, hinf_eq]
    have hZ_in_B : ((A ⊓ B).subgroupOf B).IsChermakDelgado := by
      have h := IsCentralProduct.subgroupOf_isChermakDelgado_of_sup_isChermakDelgado hcp
        le_rfl inf_le_left le_rfl inf_le_right (hZ_sup_eq.symm ▸ hZ_in_P)
      exact h.2
    let Y_A : Subgroup A := (X.subgroupOf H).map (subgroupOfEquivOfLe (le_sup_left : H ≤ P)).symm
    have hY_A_cd : Y_A.IsChermakDelgado :=
      hX_cd.map_equiv (subgroupOfEquivOfLe (le_sup_left : H ≤ P)).symm
    have hY_A_map : Y_A.map A.subtype = X.subgroupOf P := by
      ext ⟨p, hp⟩
      simp only [Y_A, A, mem_map, mem_subgroupOf, coe_subtype]
      constructor
      · rintro ⟨a, ⟨x, hxX, ha⟩, hap⟩
        have hval : (x : G) = p := by
          have h1 : (a.1 : G) = p := congrArg Subtype.val hap
          have h2 : (a.1 : G) = x.1 := by
            have := congrArg (fun u : A ↦ (u.1 : G)) ha
            simpa using this.symm
          exact h2.symm.trans h1
        exact hval ▸ hxX
      · intro hpX
        refine ⟨⟨⟨p, hp⟩, hXH hpX⟩, ⟨⟨p, hXH hpX⟩, hpX, ?_⟩, rfl⟩
        exact Subtype.ext (Subtype.ext rfl)
    have hsup_cd : (Y_A.map A.subtype ⊔ ((A ⊓ B).subgroupOf B).map B.subtype).IsChermakDelgado :=
      IsCentralProduct.isChermakDelgado_sup_map hcp hY_A_cd hZ_in_B
    have hinf_le_Y : A ⊓ B ≤ X.subgroupOf P := by
      have hZ_le_X : (center H).map H.subtype ≤ X := by
        rw [← map_subtype_subgroupOf_eq hXH]
        exact map_mono ((Group.center_le_chermakDelgadoMin H).trans
          (Group.chermakDelgadoMin_le hX_cd))
      rw [hinf_eq]
      exact subgroupOf_mono P hZ_le_X
    have hsup_eq_X : Y_A.map A.subtype ⊔ ((A ⊓ B).subgroupOf B).map B.subtype = X.subgroupOf P := by
      rw [hY_A_map, map_subtype_subgroupOf_eq inf_le_right, sup_eq_left.mpr hinf_le_Y]
    rw [hsup_eq_X] at hsup_cd
    obtain ⟨hX_G, hZX⟩ :=
      (isChermakDelgado_subgroupOf_sup_centralizer_iff hH (hXH.trans le_sup_left)).mp hsup_cd
    exact ⟨hX_G, hZX, hXH⟩
  · rintro ⟨hX_G, hZX, hXH⟩
    refine ⟨hXH, ?_⟩
    have hXP : X ≤ P := hXH.trans le_sup_left
    have hX_P : (X.subgroupOf P).IsChermakDelgado :=
      (isChermakDelgado_subgroupOf_sup_centralizer_iff hH hXP).mpr ⟨hX_G, hZX⟩
    have hX_le_A : X.subgroupOf P ≤ A := subgroupOf_mono P hXH
    have hinf_le_X : A ⊓ B ≤ X.subgroupOf P := hinf_eq ▸ subgroupOf_mono P hZX
    have hsup_eq : X.subgroupOf P ⊔ (A ⊓ B) = X.subgroupOf P := sup_eq_left.mpr hinf_le_X
    have hX_in_A : ((X.subgroupOf P).subgroupOf A).IsChermakDelgado :=
      (IsCentralProduct.subgroupOf_isChermakDelgado_of_sup_isChermakDelgado hcp
        hinf_le_X hX_le_A le_rfl inf_le_right (hsup_eq.symm ▸ hX_P)).1
    rw [← map_subgroupOfEquivOfLe_subgroupOf (le_sup_left : H ≤ P)]
    exact hX_in_A.map_equiv (subgroupOfEquivOfLe (le_sup_left : H ≤ P))

/-- Pointwise characterization of Chermak–Delgado subgroups of $H$ when $H \in \mathcal{CD}(G)$:
for $X \le H$, $X \in \mathcal{CD}(H)$ if and only if $X \in \mathcal{CD}(G)$ and
$Z(H) \le X$. -/
theorem isChermakDelgado_subgroupOf_iff_of_isChermakDelgado {H X : Subgroup G}
    (hH : H.IsChermakDelgado) (hXH : X ≤ H) :
    (X.subgroupOf H).IsChermakDelgado ↔ X.IsChermakDelgado ∧ (center H).map H.subtype ≤ X := by
  have hmem := Set.ext_iff.mp (chermakDelgadoSet_of_isChermakDelgado hH) X
  simp only [mem_chermakDelgadoSet_iff, mem_chermakDelgadoIcc_iff, hXH, true_and, and_true] at hmem
  exact hmem

/-- Every Chermak–Delgado subgroup $H \le G$ belongs to its own Chermak–Delgado lattice
$\mathcal{CD}(H)$. -/
theorem IsChermakDelgado.top_isChermakDelgado {H : Subgroup G} (hH : H.IsChermakDelgado) :
    (⊤ : Subgroup H).IsChermakDelgado := by
  have h := (isChermakDelgado_subgroupOf_iff_of_isChermakDelgado hH le_rfl).mpr
    ⟨hH, map_subtype_le_self (center H)⟩
  rwa [subgroupOf_self] at h

/-- No subgroup isomorphic to the alternating group $A_4$ can belong to the Chermak–Delgado lattice
of any finite group $G$. -/
theorem not_isChermakDelgado_of_mulEquiv_alternatingGroup_fin_four {H : Subgroup G}
    (he : Nonempty (H ≃* alternatingGroup (Fin 4))) : ¬ H.IsChermakDelgado := by
  intro hH
  obtain ⟨e⟩ := he
  have htop : ((⊤ : Subgroup H).map (e : H →* alternatingGroup (Fin 4))).IsChermakDelgado :=
    (isChermakDelgado_map_equiv_iff e ⊤).mpr (IsChermakDelgado.top_isChermakDelgado hH)
  rw [map_top_of_surjective _ e.surjective] at htop
  exact not_isChermakDelgado_top_alternatingGroup_fin_four htop

end SubgroupsInCD

/-! ### 4. Subgroups of Groups with Full Chermak–Delgado Lattice -/

section FullChermakDelgado

variable {G : Type*} [Group G] [Finite G]

/-- If a finite group $G$ satisfies $\mathcal{CD}(G) = [Z(G) : G]_{\mathcal{L}(G)}$, then every
subgroup $H \le G$ satisfies $\mathcal{CD}(H) = [Z(H) : H]_{\mathcal{L}(G)}$. -/
theorem chermakDelgadoSet_eq_Icc_of_full
    (hfull : {X : Subgroup G | X.IsChermakDelgado} = Set.Icc (center G) ⊤) (H : Subgroup G) :
    chermakDelgadoSet H = Set.Icc ((center H).map H.subtype) H := by
  let P : Subgroup G := H ⊔ centralizer (H : Set G)
  let A : Subgroup P := H.subgroupOf P
  let B : Subgroup P := (centralizer (H : Set G)).subgroupOf P
  have hcp : A.IsCentralProduct B := isCentralProduct_subgroupOf_sup_centralizer H
  have hP_cd : P.IsChermakDelgado := by
    have hmem : P ∈ Set.Icc (center G) ⊤ :=
      ⟨(center_le_centralizer (H : Set G)).trans le_sup_right, le_top⟩
    rwa [← hfull] at hmem
  have hZ_P_le_B :
      (center P).map P.subtype ≤ ((center H).map H.subtype) ⊔ centralizer (H : Set G) := by
    have hcenterP : (center P).map P.subtype =
        (center H).map H.subtype ⊔
          (center (centralizer (H : Set G))).map (centralizer (H : Set G)).subtype := by
      rw [hcp.center_eq_sup, Subgroup.map_sup, center_subgroupOf_eq_map (le_sup_left : H ≤ P),
        center_subgroupOf_eq_map (le_sup_right : centralizer (H : Set G) ≤ P)]
    rw [hcenterP]
    exact sup_le_sup_left (map_subtype_le_self _) _
  ext X
  rw [mem_chermakDelgadoSet_iff, Set.mem_Icc]
  constructor
  · rintro ⟨hXH, hX_cd⟩
    refine ⟨?_, hXH⟩
    rw [← map_subtype_subgroupOf_eq hXH]
    exact map_mono ((Group.center_le_chermakDelgadoMin H).trans
      (Group.chermakDelgadoMin_le hX_cd))
  · rintro ⟨hZX, hXH⟩
    refine ⟨hXH, ?_⟩
    have hXC_le_P : X ⊔ centralizer (H : Set G) ≤ P := sup_le_sup_right hXH _
    have hXC_cd_G : (X ⊔ centralizer (H : Set G)).IsChermakDelgado := by
      have hmem : X ⊔ centralizer (H : Set G) ∈ Set.Icc (center G) ⊤ :=
        ⟨(center_le_centralizer (H : Set G)).trans le_sup_right, le_top⟩
      rwa [← hfull] at hmem
    have hZP_le_XC : (center P).map P.subtype ≤ X ⊔ centralizer (H : Set G) :=
      hZ_P_le_B.trans (sup_le_sup_right hZX _)
    have hXC_cd_P : ((X ⊔ centralizer (H : Set G)).subgroupOf P).IsChermakDelgado :=
      (isChermakDelgado_subgroupOf_iff_of_isChermakDelgado hP_cd hXC_le_P).mpr
        ⟨hXC_cd_G, hZP_le_XC⟩
    have hX_le_A : X.subgroupOf P ≤ A := subgroupOf_mono P hXH
    have hsup_sub : X.subgroupOf P ⊔ B = (X ⊔ centralizer (H : Set G)).subgroupOf P := by
      have hXC_mul : (X : Set G) * (centralizer (H : Set G) : Set G) =
          ((X ⊔ centralizer (H : Set G) : Subgroup G) : Set G) := by
        have hnorm : X ≤ normalizer (centralizer (H : Set G) : Set G) := fun x hx ↦
          mem_normalizer_iff.mpr fun c ↦ by
            have hcomm : ∀ y ∈ centralizer (H : Set G), x * y = y * x := fun y hy ↦
              mem_centralizer_iff.mp hy x (hXH hx)
            refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
            · rwa [hcomm c hc, mul_inv_cancel_right]
            · have hc' : x * (x * c * x⁻¹) = (x * c * x⁻¹) * x := hcomm _ hc
              have heq : c = x * c * x⁻¹ := by
                calc c = x⁻¹ * (x * c * x⁻¹ * x) := by group
                  _ = x⁻¹ * (x * (x * c * x⁻¹)) := by rw [← hc']
                  _ = x * c * x⁻¹ := by group
              exact heq.symm ▸ hc
        exact (coe_mul_of_left_le_normalizer_right X (centralizer (H : Set G)) hnorm).symm
      apply le_antisymm
      · exact sup_le (subgroupOf_mono P le_sup_left) (subgroupOf_mono P le_sup_right)
      · rintro ⟨p, hp⟩ hpXC
        have hp_mul : p ∈ (X : Set G) * (centralizer (H : Set G) : Set G) := hXC_mul.symm ▸ hpXC
        obtain ⟨x, hx, c, hc, hxc⟩ := Set.mem_mul.mp hp_mul
        have hp_eq : (⟨p, hp⟩ : P) = ⟨x, mem_sup_left (hXH hx)⟩ * ⟨c, mem_sup_right hc⟩ :=
          Subtype.ext hxc.symm
        rw [hp_eq]
        exact mul_mem_sup hx hc
    have hinf_le_X : A ⊓ B ≤ X.subgroupOf P := by
      intro ⟨p, hp⟩ ⟨hpH, hpC⟩
      have hpZ : p ∈ (center H).map H.subtype := by
        rw [map_center_subgroupOf H]
        exact ⟨hpH, hpC⟩
      exact hZX hpZ
    have hX_in_A : ((X.subgroupOf P).subgroupOf A).IsChermakDelgado :=
      (IsCentralProduct.subgroupOf_isChermakDelgado_of_sup_isChermakDelgado hcp
        hinf_le_X hX_le_A inf_le_right le_rfl (hsup_sub.symm ▸ hXC_cd_P)).1
    rw [← map_subgroupOfEquivOfLe_subgroupOf (le_sup_left : H ≤ P)]
    exact hX_in_A.map_equiv (subgroupOfEquivOfLe (le_sup_left : H ≤ P))

/-- Intrinsic subgroup-lattice form: if a finite group $G$ satisfies
$\mathcal{CD}(G) = [Z(G) : G]_{\mathcal{L}(G)}$, then every subgroup $H \le G$ satisfies
$\mathcal{CD}(H) = [Z(H) : H]_{\mathcal{L}(H)}$. -/
theorem chermakDelgado_subgroup_eq_Icc_of_full
    (hfull : {X : Subgroup G | X.IsChermakDelgado} = Set.Icc (center G) ⊤) (H : Subgroup G) :
    {Y : Subgroup H | Y.IsChermakDelgado} = Set.Icc (center H) ⊤ := by
  ext Y
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, le_top, and_true]
  have hmem := Set.ext_iff.mp (chermakDelgadoSet_eq_Icc_of_full hfull H) (Y.map H.subtype)
  simp only [mem_chermakDelgadoSet_iff, subgroupOf_map_subtype_eq Y, map_subtype_le_self Y,
    true_and, Set.mem_Icc, and_true] at hmem
  rw [hmem]
  exact ⟨fun hle x hx ↦ by
      obtain ⟨y, hy, hyx⟩ := hle (mem_map_of_mem H.subtype hx)
      exact H.subtype_injective hyx ▸ hy,
    fun hle ↦ map_mono hle⟩

/-- Pointwise form: if a finite group $G$ satisfies
$\mathcal{CD}(G) = [Z(G) : G]_{\mathcal{L}(G)}$ and $X \le H \le G$, then $X \in \mathcal{CD}(H)$
if and only if $Z(H) \le X$. -/
theorem isChermakDelgado_subgroupOf_iff_center_le_of_full
    (hfull : {X : Subgroup G | X.IsChermakDelgado} = Set.Icc (center G) ⊤)
    {H X : Subgroup G} (hXH : X ≤ H) :
    (X.subgroupOf H).IsChermakDelgado ↔ (center H).map H.subtype ≤ X := by
  have hmem := Set.ext_iff.mp (chermakDelgadoSet_eq_Icc_of_full hfull H) X
  simp only [mem_chermakDelgadoSet_iff, Set.mem_Icc, hXH, true_and, and_true] at hmem
  exact hmem

end FullChermakDelgado

end Papers.arxiv_2206_12758
