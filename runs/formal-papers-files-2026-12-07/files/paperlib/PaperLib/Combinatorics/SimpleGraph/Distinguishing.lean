module

public import PaperLib.Combinatorics.SimpleGraph.Frucht
public import PaperLib.Combinatorics.StructuralDecomposition.Split
public import PaperLib.GroupTheory.GroupAction.BaseControlling.WreathProduct
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Distinguishing Numbers, Determining Sets, and Cost Numbers of Simple Graphs

Reusable theory of graph-automorphism permutation actions, distinguishing colorings, distinguishing
numbers $D(G)$, determining sets and determining numbers $\mathrm{Det}(G)$, distinguishing classes
and cost numbers $\rho(G)$, Boutin's distinguishing-class characterization, twin-neighborhood
induced-subgraph restriction, complement and isomorphism invariance, and canonical benchmark graph
families.

## Main declarations

* **Automorphism permutation action**: `SimpleGraph.autToPermHom`, `SimpleGraph.autPermSubgroup`,
  `SimpleGraph.autMulEquivPermSubgroup`.
* **Distinguishing colorings and number**: `SimpleGraph.IsDistinguishingColoring`,
  `SimpleGraph.IsDistinguishable`, `SimpleGraph.distinguishingNumber`,
  `SimpleGraph.isLeast_distinguishingNumber`,
  `SimpleGraph.distinguishingNumber_eq_mulAction_distinguishingNumber`.
* **Determining sets and cost number**: `SimpleGraph.IsDeterminingSet`,
  `SimpleGraph.determiningNumber`, `SimpleGraph.isLeast_determiningNumber`,
  `SimpleGraph.determiningNumber_eq_mulAction_baseSize`, `SimpleGraph.IsDistinguishingClass`,
  `SimpleGraph.isDistinguishingClass_iff_isDeterminingSet`, `SimpleGraph.costNumber`,
  `SimpleGraph.isLeast_costNumber`, `SimpleGraph.costNumber_eq_sInf_twoColoring`,
  `SimpleGraph.determiningNumber_le_costNumber`, `SimpleGraph.two_mul_costNumber_le_natCard`.
* **Induced restriction, complement, and isomorphism invariance**:
  `SimpleGraph.extendAutOfEqNeighborSetDiff`, `SimpleGraph.IsDistinguishingColoring.induce`,
  `SimpleGraph.distinguishingNumber_induce_le`, `SimpleGraph.distinguishingNumber_compl`,
  `SimpleGraph.determiningNumber_compl`, `SimpleGraph.costNumber_compl`,
  `SimpleGraph.Iso.distinguishingNumber_eq`, `SimpleGraph.Iso.determiningNumber_eq`,
  `SimpleGraph.Iso.costNumber_eq`.
* **Canonical graph families**: `SimpleGraph.distinguishingNumber_top`,
  `SimpleGraph.determiningNumber_top`, `SimpleGraph.distinguishingNumber_twoK2Graph`,
  `SimpleGraph.distinguishingNumber_cycleGraph_four`,
  `SimpleGraph.distinguishingNumber_cycleGraph_five`, `SimpleGraph.distinguishingNumber_pathGraph`,
  `SimpleGraph.determiningNumber_pathGraph`, `SimpleGraph.costNumber_pathGraph`,
  `SimpleGraph.distinguishingNumber_rigidSixGraph`,
  `SimpleGraph.determiningNumber_rigidSixGraph`, `SimpleGraph.costNumber_rigidSixGraph`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Automorphism Permutation Subgroup -/

section AutPerm

variable {V : Type*}

/-- Canonical monoid homomorphism sending a graph automorphism `φ : G ≃g G` to its underlying
vertex permutation in `Equiv.Perm V`. -/
def autToPermHom (G : SimpleGraph V) : (G ≃g G) →* Equiv.Perm V where
  toFun φ := φ.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional expansion of `SimpleGraph.autToPermHom`. -/
lemma autToPermHom_def (G : SimpleGraph V) (φ : G ≃g G) : G.autToPermHom φ = φ.toEquiv := rfl

@[simp, grind =]
lemma autToPermHom_apply (G : SimpleGraph V) (φ : G ≃g G) (v : V) :
    G.autToPermHom φ v = φ v := rfl

/-- `SimpleGraph.autToPermHom` is injective. -/
theorem autToPermHom_injective (G : SimpleGraph V) : Function.Injective G.autToPermHom :=
  fun _ _ h ↦ RelIso.ext (fun v ↦ Equiv.congr_fun h v)

/-- The image of `Aut(G)` in `Equiv.Perm V`. -/
def autPermSubgroup (G : SimpleGraph V) : Subgroup (Equiv.Perm V) := (G.autToPermHom).range

/-- Definitional expansion of `SimpleGraph.autPermSubgroup`. -/
lemma autPermSubgroup_def (G : SimpleGraph V) :
    G.autPermSubgroup = (G.autToPermHom).range := rfl

@[simp, grind =]
theorem mem_autPermSubgroup_iff {G : SimpleGraph V} {σ : Equiv.Perm V} :
    σ ∈ G.autPermSubgroup ↔ ∃ φ : G ≃g G, φ.toEquiv = σ := Iff.rfl

/-- Membership in `G.autPermSubgroup` expressed via adjacency preservation. -/
theorem mem_autPermSubgroup_iff_map_adj {G : SimpleGraph V} {σ : Equiv.Perm V} :
    σ ∈ G.autPermSubgroup ↔ ∀ u v : V, G.Adj (σ u) (σ v) ↔ G.Adj u v := by
  refine ⟨fun ⟨φ, hφ⟩ u v ↦ ?_, fun h ↦ ⟨⟨σ, fun {a b} ↦ h a b⟩, rfl⟩⟩
  rw [← hφ]; exact φ.map_rel_iff

/-- Canonical group isomorphism `(G ≃g G) ≃* G.autPermSubgroup`. -/
noncomputable def autMulEquivPermSubgroup (G : SimpleGraph V) :
    (G ≃g G) ≃* G.autPermSubgroup :=
  MonoidHom.ofInjective G.autToPermHom_injective

/-- Definitional expansion of `SimpleGraph.autMulEquivPermSubgroup`. -/
lemma autMulEquivPermSubgroup_def (G : SimpleGraph V) (φ : G ≃g G) :
    (G.autMulEquivPermSubgroup φ : Equiv.Perm V) = φ.toEquiv := rfl

@[simp, grind =]
lemma autMulEquivPermSubgroup_apply (G : SimpleGraph V) (φ : G ≃g G) (v : V) :
    (G.autMulEquivPermSubgroup φ : Equiv.Perm V) v = φ v := rfl

@[simp, grind =]
lemma autMulEquivPermSubgroup_symm_apply (G : SimpleGraph V) (σ : G.autPermSubgroup) (v : V) :
    G.autMulEquivPermSubgroup.symm σ v = (σ : Equiv.Perm V) v := by
  obtain ⟨φ, hφ⟩ := σ.2
  have hs : G.autMulEquivPermSubgroup φ = σ := Subtype.ext hφ
  rw [← hs, MulEquiv.symm_apply_apply]
  rfl

end AutPerm

/-! ### 2. Distinguishing Colorings and Distinguishing Number -/

section DistinguishingNumber

variable {V C C' : Type*} {G : SimpleGraph V}

/-- A vertex coloring `c : V → C` is a **distinguishing coloring** of `G` if the identity is the
only automorphism of `G` preserving all vertex colors. -/
def IsDistinguishingColoring (G : SimpleGraph V) (c : V → C) : Prop :=
  ∀ φ : G ≃g G, (∀ v : V, c (φ v) = c v) → φ = 1

/-- Definitional expansion of `SimpleGraph.IsDistinguishingColoring`. -/
lemma isDistinguishingColoring_def (G : SimpleGraph V) (c : V → C) :
    G.IsDistinguishingColoring c = (∀ φ : G ≃g G, (∀ v : V, c (φ v) = c v) → φ = 1) := rfl

@[grind =]
theorem isDistinguishingColoring_iff {c : V → C} :
    G.IsDistinguishingColoring c ↔ ∀ φ : G ≃g G, (∀ v : V, c (φ v) = c v) → φ = 1 := Iff.rfl

/-- Postcomposing a distinguishing coloring with an injective map preserves distinguishingness. -/
theorem IsDistinguishingColoring.comp_injective {c : V → C} {f : C → C'}
    (hc : G.IsDistinguishingColoring c) (hf : Function.Injective f) :
    G.IsDistinguishingColoring (f ∘ c) :=
  fun φ hφ ↦ hc φ fun v ↦ hf (hφ v)

/-- Postcomposing by an injective map characterizes distinguishingness. -/
theorem isDistinguishingColoring_comp_iff {c : V → C} {f : C → C'}
    (hf : Function.Injective f) :
    G.IsDistinguishingColoring (f ∘ c) ↔ G.IsDistinguishingColoring c :=
  ⟨fun h φ hφ ↦ h φ fun v ↦ congrArg f (hφ v), fun hc ↦ hc.comp_injective hf⟩

/-- `G` is **`d`-distinguishable** if it admits a distinguishing coloring with `Fin d` colors. -/
def IsDistinguishable (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ c : V → Fin d, G.IsDistinguishingColoring c

/-- Definitional expansion of `SimpleGraph.IsDistinguishable`. -/
lemma isDistinguishable_def (G : SimpleGraph V) (d : ℕ) :
    G.IsDistinguishable d = ∃ c : V → Fin d, G.IsDistinguishingColoring c := rfl

/-- Monotonicity of `SimpleGraph.IsDistinguishable` in the palette size. -/
theorem IsDistinguishable.mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (h : G.IsDistinguishable d₁) :
    G.IsDistinguishable d₂ := by
  obtain ⟨c, hc⟩ := h
  exact ⟨Fin.castLE hd ∘ c, hc.comp_injective (Fin.castLE_injective hd)⟩

/-- Every graph on a finite vertex type is `Nat.card V`-distinguishable via an injective
coloring. -/
theorem isDistinguishable_natCard (G : SimpleGraph V) [Finite V] :
    G.IsDistinguishable (Nat.card V) := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  refine ⟨e, fun φ hφ ↦ RelIso.ext fun v ↦ e.injective (hφ v)⟩

/-- The **distinguishing number** $D(G)$: the least natural number `d` such that `G` is
`d`-distinguishable (defaulting to `0` if no finite palette suffices). -/
noncomputable def distinguishingNumber (G : SimpleGraph V) : ℕ :=
  sInf {d : ℕ | G.IsDistinguishable d}

/-- Definitional expansion of `SimpleGraph.distinguishingNumber`. -/
lemma distinguishingNumber_def (G : SimpleGraph V) :
    G.distinguishingNumber = sInf {d : ℕ | G.IsDistinguishable d} := rfl

/-- On a finite vertex type, `G.distinguishingNumber` is the least palette size distinguishing
`G`. -/
theorem isLeast_distinguishingNumber (G : SimpleGraph V) [Finite V] :
    IsLeast {d : ℕ | G.IsDistinguishable d} G.distinguishingNumber :=
  ⟨Nat.sInf_mem ⟨Nat.card V, G.isDistinguishable_natCard⟩, fun _ hd ↦ Nat.sInf_le hd⟩

/-- A `d`-distinguishing coloring gives `G.distinguishingNumber ≤ d`. -/
theorem distinguishingNumber_le_of_isDistinguishingColoring {d : ℕ} {c : V → Fin d}
    (hc : G.IsDistinguishingColoring c) : G.distinguishingNumber ≤ d :=
  Nat.sInf_le ⟨c, hc⟩

/-- Being `d`-distinguishable implies `G.distinguishingNumber ≤ d`. -/
theorem distinguishingNumber_le_of_isDistinguishable {d : ℕ} (hd : G.IsDistinguishable d) :
    G.distinguishingNumber ≤ d := Nat.sInf_le hd

/-- On a finite vertex type, `G.distinguishingNumber ≤ d` iff `G` is `d`-distinguishable. -/
theorem distinguishingNumber_le_iff [Finite V] {d : ℕ} :
    G.distinguishingNumber ≤ d ↔ G.IsDistinguishable d :=
  ⟨fun h ↦ (G.isLeast_distinguishingNumber).1.mono h,
    G.distinguishingNumber_le_of_isDistinguishable⟩

/-- Upper bound `G.distinguishingNumber ≤ Nat.card V` on finite vertex types. -/
theorem distinguishingNumber_le_natCard (G : SimpleGraph V) [Finite V] :
    G.distinguishingNumber ≤ Nat.card V :=
  (G.isLeast_distinguishingNumber).2 G.isDistinguishable_natCard

/-- A graph on a nonempty finite vertex type has positive distinguishing number. -/
theorem one_le_distinguishingNumber (G : SimpleGraph V) [Finite V] [Nonempty V] :
    1 ≤ G.distinguishingNumber := by
  by_contra hlt
  have hzero : G.distinguishingNumber = 0 := by omega
  obtain ⟨c, _⟩ := hzero ▸ (G.isLeast_distinguishingNumber).1
  exact Fin.elim0 (c (Classical.arbitrary V))

/-- A graph on a nonempty finite vertex type has distinguishing number `1` iff it is rigid. -/
theorem distinguishingNumber_eq_one_iff (G : SimpleGraph V) [Finite V] [Nonempty V] :
    G.distinguishingNumber = 1 ↔ Subsingleton (G ≃g G) := by
  refine ⟨fun h1 ↦ ⟨fun φ ψ ↦ ?_⟩, fun _ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := h1 ▸ (G.isLeast_distinguishingNumber).1
    have hφ : φ = 1 := hc φ fun v ↦ Subsingleton.elim (c (φ v)) (c v)
    have hψ : ψ = 1 := hc ψ fun v ↦ Subsingleton.elim (c (ψ v)) (c v)
    exact hφ.trans hψ.symm
  · exact le_antisymm (G.distinguishingNumber_le_of_isDistinguishingColoring
      (c := fun _ ↦ (0 : Fin 1)) fun φ _ ↦ Subsingleton.elim φ 1) G.one_le_distinguishingNumber

/-- Any nonempty finite graph with a nontrivial automorphism satisfies
`2 ≤ G.distinguishingNumber`. -/
theorem two_le_distinguishingNumber_of_nontrivial_aut (G : SimpleGraph V) [Finite V] [Nonempty V]
    (h : Nontrivial (G ≃g G)) : 2 ≤ G.distinguishingNumber := by
  have h1 := G.one_le_distinguishingNumber
  have hne : G.distinguishingNumber ≠ 1 := fun heq ↦
    not_subsingleton_iff_nontrivial.mpr h ((G.distinguishingNumber_eq_one_iff).mp heq)
  omega

/-- The color classes of a distinguishing coloring form a distinguishing partition for
`G.autPermSubgroup`. -/
theorem IsDistinguishingColoring.isDistinguishingPartition {c : V → C}
    (hc : G.IsDistinguishingColoring c) :
    PaperLib.MulAction.IsDistinguishingPartition G.autPermSubgroup
      (Set.range fun k : Set.range c ↦ c ⁻¹' {k.1}) := by
  rw [PaperLib.MulAction.isDistinguishingPartition_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨⟨_, v, rfl⟩, hempty⟩
    have hv : v ∈ c ⁻¹' {c v} := Set.mem_singleton (c v)
    dsimp only at hempty
    rw [hempty] at hv
    exact hv
  · intro v
    refine ⟨c ⁻¹' {c v}, ⟨⟨⟨c v, ⟨v, rfl⟩⟩, rfl⟩, Set.mem_singleton (c v)⟩, ?_⟩
    rintro B ⟨⟨k, rfl⟩, hvk⟩
    ext w
    have hk : c v = k.1 := hvk
    simp [hk]
  · intro σ hσ
    obtain ⟨φ, hφ⟩ := σ.2
    have hfix : ∀ v : V, c (φ v) = c v := fun v ↦ by
      have himg := hσ (c ⁻¹' {c v}) ⟨⟨c v, ⟨v, rfl⟩⟩, rfl⟩
      have hmem : (σ : Equiv.Perm V) v ∈ (σ : Equiv.Perm V) '' (c ⁻¹' {c v}) :=
        ⟨v, Set.mem_singleton (c v), rfl⟩
      rw [himg] at hmem
      have hsub : φ v = (σ : Equiv.Perm V) v := by rw [← hφ]; rfl
      rw [hsub]
      exact hmem
    exact Subtype.ext (by rw [← hφ, hc φ hfix]; rfl)

/-- Group-action characterization: on a finite vertex type, `G.distinguishingNumber` equals
`PaperLib.MulAction.distinguishingNumber G.autPermSubgroup`. -/
theorem distinguishingNumber_eq_mulAction_distinguishingNumber (G : SimpleGraph V) [Finite V] :
    G.distinguishingNumber = PaperLib.MulAction.distinguishingNumber G.autPermSubgroup := by
  classical
  apply le_antisymm
  · obtain ⟨S, hSdist, hcard⟩ :=
      (PaperLib.MulAction.isLeast_distinguishingNumber G.autPermSubgroup).1
    obtain ⟨⟨_, huniq⟩, hstab⟩ := PaperLib.MulAction.isDistinguishingPartition_iff.mp hSdist
    have hSfin : S.Finite := Set.toFinite S
    have : Finite S := hSfin.to_subtype
    let e : S ≃ Fin S.ncard := Finite.equivFinOfCardEq (Nat.card_coe_set_eq S)
    let partOf : V → S := fun v ↦ ⟨(huniq v).choose, (huniq v).choose_spec.1.1⟩
    have hpart_unique : ∀ v : V, ∀ B : S, v ∈ B.1 ↔ partOf v = B := fun v B ↦
      ⟨fun hvB ↦ Subtype.ext ((huniq v).unique ⟨B.2, hvB⟩ (huniq v).choose_spec.1).symm,
        fun h ↦ h ▸ (huniq v).choose_spec.1.2⟩
    let c : V → Fin S.ncard := fun v ↦ e (partOf v)
    have hc : G.IsDistinguishingColoring c := fun φ hφ ↦ by
      have hfix : ∀ B ∈ S, φ.toEquiv '' B = B := fun B hB ↦ by
        ext w
        refine ⟨?_, fun hw ↦ ⟨φ.symm w, ?_, by simp⟩⟩
        · rintro ⟨u, hu, rfl⟩
          exact (hpart_unique (φ u) ⟨B, hB⟩).mpr
            ((e.injective (hφ u)).trans ((hpart_unique u ⟨B, hB⟩).mp hu))
        · have h1 : partOf (φ (φ.symm w)) = partOf (φ.symm w) := e.injective (hφ (φ.symm w))
          simp only [RelIso.apply_symm_apply] at h1
          exact (hpart_unique (φ.symm w) ⟨B, hB⟩).mpr
            (h1.symm.trans ((hpart_unique w ⟨B, hB⟩).mp hw))
      exact G.autToPermHom_injective (congrArg Subtype.val (hstab ⟨φ.toEquiv, ⟨φ, rfl⟩⟩ hfix))
    simpa [hcard] using G.distinguishingNumber_le_of_isDistinguishingColoring hc
  · obtain ⟨c, hc⟩ := (G.isLeast_distinguishingNumber).1
    let f : Set.range c → Set V := fun k ↦ c ⁻¹' {k.1}
    have hle : (Set.range f).ncard ≤ G.distinguishingNumber := by
      have h1 : (Set.range f).ncard ≤ Nat.card (Set.range c) := by
        rw [← Set.image_univ, ← Set.ncard_univ (α := Set.range c)]
        exact Set.ncard_image_le Set.finite_univ
      have h2 : Nat.card (Set.range c) ≤ Nat.card (Fin G.distinguishingNumber) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective
      simpa using h1.trans h2
    exact ((PaperLib.MulAction.isLeast_distinguishingNumber G.autPermSubgroup).2
      ⟨Set.range f, hc.isDistinguishingPartition, rfl⟩).trans hle

end DistinguishingNumber

/-! ### 3. Determining Sets, Distinguishing Classes, and Cost Number -/

section DeterminingAndCost

variable {V : Type*} {G : SimpleGraph V}

/-- A subset `S : Set V` is a **determining set** for `G` if the identity is the only
automorphism of `G` fixing every vertex of `S`. -/
def IsDeterminingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ φ : G ≃g G, (∀ v ∈ S, φ v = v) → φ = 1

/-- Definitional expansion of `SimpleGraph.IsDeterminingSet`. -/
lemma isDeterminingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsDeterminingSet S = (∀ φ : G ≃g G, (∀ v ∈ S, φ v = v) → φ = 1) := rfl

@[grind =]
lemma isDeterminingSet_iff {S : Set V} :
    G.IsDeterminingSet S ↔ ∀ φ : G ≃g G, (∀ v ∈ S, φ v = v) → φ = 1 := Iff.rfl

/-- Any superset of a determining set is a determining set. -/
theorem IsDeterminingSet.mono {S T : Set V} (hST : S ⊆ T) (hS : G.IsDeterminingSet S) :
    G.IsDeterminingSet T :=
  fun φ hφ ↦ hS φ fun v hv ↦ hφ v (hST hv)

/-- `Set.univ` is always a determining set. -/
theorem isDeterminingSet_univ (G : SimpleGraph V) : G.IsDeterminingSet Set.univ :=
  fun _ hφ ↦ RelIso.ext fun v ↦ hφ v (Set.mem_univ v)

/-- A tuple `f : Fin m → V` is regular for `G.autPermSubgroup` iff `Set.range f` is a
determining set of `G`. -/
theorem isRegularTuple_iff_isDeterminingSet_range {m : ℕ} (f : Fin m → V) :
    PaperLib.MulAction.IsRegularTuple G.autPermSubgroup f ↔ G.IsDeterminingSet (Set.range f) := by
  rw [PaperLib.MulAction.isRegularTuple_iff_forall_smul_eq, isDeterminingSet_iff]
  refine ⟨fun h φ hφ ↦ ?_, fun h σ hσ ↦ ?_⟩
  · exact G.autToPermHom_injective (congrArg Subtype.val
      (h ⟨φ.toEquiv, ⟨φ, rfl⟩⟩ fun i ↦ hφ (f i) ⟨i, rfl⟩))
  · obtain ⟨φ, hφ⟩ := σ.2
    have h1 := h φ fun v ⟨i, hi⟩ ↦ by
      rw [← hi]
      have hsi : (σ : Equiv.Perm V) (f i) = f i := hσ i
      rwa [← hφ] at hsi
    exact Subtype.ext (by rw [← hφ, h1]; rfl)

/-- The **determining number** $\mathrm{Det}(G)$: the minimum size of a finite determining set. -/
noncomputable def determiningNumber (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Set V, G.IsDeterminingSet S ∧ S.Finite ∧ S.ncard = n}

/-- Definitional expansion of `SimpleGraph.determiningNumber`. -/
lemma determiningNumber_def (G : SimpleGraph V) :
    G.determiningNumber =
      sInf {n : ℕ | ∃ S : Set V, G.IsDeterminingSet S ∧ S.Finite ∧ S.ncard = n} := rfl

/-- On a finite vertex type, `G.determiningNumber` is the least cardinality of a determining
set of `G`. -/
theorem isLeast_determiningNumber (G : SimpleGraph V) [Finite V] :
    IsLeast {n : ℕ | ∃ S : Set V, G.IsDeterminingSet S ∧ S.ncard = n} G.determiningNumber := by
  have hset : {n : ℕ | ∃ S : Set V, G.IsDeterminingSet S ∧ S.ncard = n} =
      {n : ℕ | ∃ S : Set V, G.IsDeterminingSet S ∧ S.Finite ∧ S.ncard = n} := by
    ext n
    exact ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S, hS, Set.toFinite S, hc⟩, fun ⟨S, hS, _, hc⟩ ↦ ⟨S, hS, hc⟩⟩
  rw [hset, determiningNumber_def]
  have hne : {n : ℕ | ∃ S : Set V, G.IsDeterminingSet S ∧ S.Finite ∧ S.ncard = n}.Nonempty :=
    ⟨Nat.card V, Set.univ, G.isDeterminingSet_univ, Set.finite_univ, Set.ncard_univ V⟩
  exact ⟨Nat.sInf_mem hne, fun _ hr ↦ Nat.sInf_le hr⟩

/-- Any finite determining set bounds `G.determiningNumber` from above. -/
theorem determiningNumber_le_of_isDeterminingSet {S : Set V} (hfin : S.Finite)
    (hS : G.IsDeterminingSet S) : G.determiningNumber ≤ S.ncard :=
  Nat.sInf_le ⟨S, hS, hfin, rfl⟩

/-- On a finite vertex type, `G.determiningNumber ≤ n` iff there is a determining set of size
at most `n`. -/
theorem determiningNumber_le_iff [Finite V] {n : ℕ} :
    G.determiningNumber ≤ n ↔ ∃ S : Set V, G.IsDeterminingSet S ∧ S.ncard ≤ n :=
  ⟨fun h ↦ let ⟨S, hS, hc⟩ := (G.isLeast_determiningNumber).1; ⟨S, hS, hc ▸ h⟩,
    fun ⟨S, hS, hle⟩ ↦ (G.determiningNumber_le_of_isDeterminingSet (Set.toFinite S) hS).trans hle⟩

/-- Permutation-base characterization: on a finite vertex type, `G.determiningNumber` equals
`PaperLib.MulAction.baseSize G.autPermSubgroup V`. -/
theorem determiningNumber_eq_mulAction_baseSize (G : SimpleGraph V) [Finite V] :
    G.determiningNumber = PaperLib.MulAction.baseSize G.autPermSubgroup V := by
  classical
  apply le_antisymm
  · by_cases hne : IsEmpty V
    · have h0 : G.determiningNumber = 0 := Nat.eq_zero_of_le_zero <| by
        simpa using G.determiningNumber_le_of_isDeterminingSet Set.finite_empty
          fun _ _ ↦ RelIso.ext fun v ↦ isEmptyElim v
      rw [h0]; exact Nat.zero_le _
    rw [not_isEmpty_iff] at hne
    obtain ⟨f, hf⟩ := PaperLib.MulAction.exists_isRegularTuple_of_baseSize_le
      (G := G.autPermSubgroup) (Ω := V) (le_refl _)
    have hdet : G.IsDeterminingSet (Set.range f) :=
      (isRegularTuple_iff_isDeterminingSet_range f).mp hf
    have hcard : (Set.range f).ncard ≤ PaperLib.MulAction.baseSize G.autPermSubgroup V := by
      rw [← Set.image_univ]
      exact (Set.ncard_image_le Set.finite_univ).trans (by rw [Set.ncard_univ, Nat.card_fin])
    exact (G.determiningNumber_le_of_isDeterminingSet (Set.finite_range f) hdet).trans hcard
  · obtain ⟨S, hS, hcard⟩ := (G.isLeast_determiningNumber).1
    have : Finite S := (Set.toFinite S).to_subtype
    let e : Fin S.ncard ≃ S := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq S)).symm
    let f : Fin S.ncard → V := fun i ↦ (e i).1
    have hrange : Set.range f = S := by
      ext v
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hv ↦ ⟨e.symm ⟨v, hv⟩, by simp [f]⟩⟩
    have hf : PaperLib.MulAction.IsRegularTuple G.autPermSubgroup f :=
      (isRegularTuple_iff_isDeterminingSet_range f).mpr (hrange.symm ▸ hS)
    exact (PaperLib.MulAction.baseSize_le_of_isRegularTuple hf).trans hcard.le

/-- A vertex subset `S : Set V` is a **distinguishing class** of `G` if the `2`-coloring given
by membership in `S` distinguishes `G`. -/
def IsDistinguishingClass (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsDistinguishingColoring (fun v ↦ v ∈ S)

/-- Definitional expansion of `SimpleGraph.IsDistinguishingClass`. -/
lemma isDistinguishingClass_def (G : SimpleGraph V) (S : Set V) :
    G.IsDistinguishingClass S = G.IsDistinguishingColoring (fun v ↦ v ∈ S) := rfl

/-- Setwise characterization: `S` is a distinguishing class iff `1` is the only automorphism
fixing `S` setwise (`φ '' S = S`). -/
@[grind =]
theorem isDistinguishingClass_iff_setImage {S : Set V} :
    G.IsDistinguishingClass S ↔ ∀ φ : G ≃g G, φ '' S = S → φ = 1 := by
  refine ⟨fun h φ hφ ↦ h φ fun v ↦ propext ?_, fun h φ hφ ↦ h φ ?_⟩
  · refine ⟨fun hmem ↦ ?_, fun hv ↦ hφ ▸ ⟨v, hv, rfl⟩⟩
    obtain ⟨u, hu, huw⟩ := hφ.symm ▸ hmem
    exact φ.injective huw ▸ hu
  · ext w
    refine ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ (eq_iff_iff.mp (hφ v)).mpr hv,
      fun hw ↦ ⟨φ.symm w, ?_, by simp⟩⟩
    exact (eq_iff_iff.mp (hφ (φ.symm w))).mp (by simpa using hw)

/-- Two-coloring characterization: `S` is a distinguishing class iff there exists a
`2`-distinguishing coloring `c : V → Fin 2` having `S` as its `0`-color class. -/
theorem isDistinguishingClass_iff_exists_finTwo {S : Set V} :
    G.IsDistinguishingClass S ↔
      ∃ c : V → Fin 2, G.IsDistinguishingColoring c ∧ {v | c v = 0} = S := by
  classical
  refine ⟨fun h ↦ ⟨fun v ↦ if v ∈ S then 0 else 1, fun φ hφ ↦ h φ fun v ↦ ?_, ?_⟩,
    fun ⟨c, hc, hS⟩ φ hφ ↦ hc φ fun v ↦ ?_⟩
  · have hfv := hφ v
    by_cases hv : v ∈ S <;> by_cases hfvS : φ v ∈ S <;> simp [hv, hfvS] at hfv ⊢
  · ext v; by_cases hv : v ∈ S <;> simp [hv]
  · have heqv : c (φ v) = 0 ↔ c v = 0 := by
      simpa [← hS] using propext (eq_iff_iff.mp (hφ v))
    have h1 := (c (φ v)).isLt
    have h2 := (c v).isLt
    exact Fin.ext (by omega)

/-- Complement symmetry of distinguishing classes. -/
@[simp]
theorem isDistinguishingClass_compl_iff {S : Set V} :
    G.IsDistinguishingClass Sᶜ ↔ G.IsDistinguishingClass S := by
  simp only [isDistinguishingClass_def, isDistinguishingColoring_iff]
  refine ⟨fun h φ hφ ↦ h φ fun v ↦ ?_, fun h φ hφ ↦ h φ fun v ↦ ?_⟩
  · exact propext (not_congr (eq_iff_iff.mp (hφ v)))
  · simpa [not_not] using propext (not_congr (eq_iff_iff.mp (hφ v)))

/-- A graph is `2`-distinguishable iff it admits a distinguishing class. -/
theorem isDistinguishable_two_iff_exists_isDistinguishingClass :
    G.IsDistinguishable 2 ↔ ∃ S : Set V, G.IsDistinguishingClass S :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨{v | c v = 0}, isDistinguishingClass_iff_exists_finTwo.mpr ⟨c, hc, rfl⟩⟩,
    fun ⟨_, hS⟩ ↦ let ⟨c, hc, _⟩ := isDistinguishingClass_iff_exists_finTwo.mp hS; ⟨c, hc⟩⟩

/-- Boutin's characterization of distinguishing classes: `S` is a distinguishing class of `G` iff
`S` is a determining set of `G` and every automorphism fixing `S` setwise fixes `S` pointwise. -/
theorem isDistinguishingClass_iff_isDeterminingSet (G : SimpleGraph V) (S : Set V) :
    G.IsDistinguishingClass S ↔
      G.IsDeterminingSet S ∧ ∀ φ : G ≃g G, φ '' S = S → ∀ s ∈ S, φ s = s := by
  rw [isDistinguishingClass_iff_setImage]
  refine ⟨fun h ↦ ⟨fun φ hφ ↦ h φ ?_, fun φ hφ s _ ↦ by rw [h φ hφ]; rfl⟩,
    fun ⟨hdet, hfix⟩ φ hφ ↦ hdet φ (hfix φ hφ)⟩
  ext w
  exact ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ (hφ v hv).symm ▸ hv, fun hw ↦ ⟨w, hw, hφ w hw⟩⟩

/-- Every distinguishing class is a determining set. -/
theorem IsDistinguishingClass.isDeterminingSet {S : Set V} (hS : G.IsDistinguishingClass S) :
    G.IsDeterminingSet S :=
  ((G.isDistinguishingClass_iff_isDeterminingSet S).mp hS).1

/-- A distinguishing class witnesses `2`-distinguishability. -/
theorem IsDistinguishingClass.isDistinguishable_two {S : Set V} (hS : G.IsDistinguishingClass S) :
    G.IsDistinguishable 2 :=
  isDistinguishable_two_iff_exists_isDistinguishingClass.mpr ⟨S, hS⟩

/-- The **cost number** $\rho(G)$: the minimum size of a finite distinguishing class of `G`
(defaulting to `0` if `G` is not `2`-distinguishable). -/
noncomputable def costNumber (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Set V, G.IsDistinguishingClass S ∧ S.Finite ∧ S.ncard = n}

/-- Definitional expansion of `SimpleGraph.costNumber`. -/
lemma costNumber_def (G : SimpleGraph V) :
    G.costNumber =
      sInf {n : ℕ | ∃ S : Set V, G.IsDistinguishingClass S ∧ S.Finite ∧ S.ncard = n} := rfl

/-- Any finite distinguishing class bounds `G.costNumber` from above. -/
theorem costNumber_le_of_isDistinguishingClass {S : Set V} (hfin : S.Finite)
    (hS : G.IsDistinguishingClass S) : G.costNumber ≤ S.ncard :=
  Nat.sInf_le ⟨S, hS, hfin, rfl⟩

/-- On a `2`-distinguishable graph on a finite vertex type, `G.costNumber` is the least
cardinality of a distinguishing class of `G`. -/
theorem isLeast_costNumber (G : SimpleGraph V) [Finite V] (h2 : G.IsDistinguishable 2) :
    IsLeast {n : ℕ | ∃ S : Set V, G.IsDistinguishingClass S ∧ S.ncard = n} G.costNumber := by
  have hset : {n : ℕ | ∃ S : Set V, G.IsDistinguishingClass S ∧ S.ncard = n} =
      {n : ℕ | ∃ S : Set V, G.IsDistinguishingClass S ∧ S.Finite ∧ S.ncard = n} := by
    ext n
    exact ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S, hS, Set.toFinite S, hc⟩, fun ⟨S, hS, _, hc⟩ ↦ ⟨S, hS, hc⟩⟩
  rw [hset, costNumber_def]
  obtain ⟨S, hS⟩ := isDistinguishable_two_iff_exists_isDistinguishingClass.mp h2
  exact ⟨Nat.sInf_mem ⟨S.ncard, S, hS, Set.toFinite S, rfl⟩, fun _ hn ↦ Nat.sInf_le hn⟩

/-- Equivalence with minimum smaller-color-class size across `2`-distinguishing colorings. -/
theorem costNumber_eq_sInf_twoColoring (G : SimpleGraph V) [Finite V] :
    G.costNumber =
      sInf {n : ℕ | ∃ c : V → Fin 2, G.IsDistinguishingColoring c ∧
        min {v | c v = 0}.ncard {v | c v = 1}.ncard = n} := by
  by_cases h2 : G.IsDistinguishable 2
  · apply le_antisymm
    · obtain ⟨S, hS, hcard⟩ := (G.isLeast_costNumber h2).1
      rw [← hcard]
      refine le_csInf (let ⟨c, hc⟩ := h2; ⟨_, c, hc, rfl⟩) ?_
      rintro n ⟨c, hc, rfl⟩
      have hS0 : G.IsDistinguishingClass {v | c v = 0} :=
        isDistinguishingClass_iff_exists_finTwo.mpr ⟨c, hc, rfl⟩
      have hS1_eq : {v | c v = 1} = ({v | c v = 0} : Set V)ᶜ := by
        ext v; have := (c v).isLt; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]; omega
      have hS1 : G.IsDistinguishingClass {v | c v = 1} :=
        hS1_eq ▸ isDistinguishingClass_compl_iff.mpr hS0
      rw [hcard]
      exact le_min (G.costNumber_le_of_isDistinguishingClass (Set.toFinite _) hS0)
        (G.costNumber_le_of_isDistinguishingClass (Set.toFinite _) hS1)
    · obtain ⟨S, hS, hcard⟩ := (G.isLeast_costNumber h2).1
      obtain ⟨c, hc, hS0⟩ := isDistinguishingClass_iff_exists_finTwo.mp hS
      calc sInf {n : ℕ | ∃ c : V → Fin 2, G.IsDistinguishingColoring c ∧
            min {v | c v = 0}.ncard {v | c v = 1}.ncard = n}
          ≤ min {v | c v = 0}.ncard {v | c v = 1}.ncard := Nat.sInf_le ⟨c, hc, rfl⟩
        _ ≤ {v | c v = 0}.ncard := min_le_left _ _
        _ = G.costNumber := by rw [hS0, hcard]
  · have hA0 : {n : ℕ | ∃ S : Set V, G.IsDistinguishingClass S ∧ S.Finite ∧ S.ncard = n} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro S hS _ _; exact h2 hS.isDistinguishable_two
    have hB0 : {n : ℕ | ∃ c : V → Fin 2, G.IsDistinguishingColoring c ∧
        min {v | c v = 0}.ncard {v | c v = 1}.ncard = n} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro c hc _; exact h2 ⟨c, hc⟩
    rw [costNumber_def, hA0, hB0]

/-- Lower bound `G.determiningNumber ≤ G.costNumber` on `2`-distinguishable finite graphs. -/
theorem determiningNumber_le_costNumber (G : SimpleGraph V) [Finite V]
    (h2 : G.IsDistinguishable 2) :
    G.determiningNumber ≤ G.costNumber := by
  obtain ⟨S, hS, hcard⟩ := (G.isLeast_costNumber h2).1
  rw [← hcard]
  exact G.determiningNumber_le_of_isDeterminingSet (Set.toFinite S) hS.isDeterminingSet

/-- A `2`-distinguishable finite graph has cost at most `Nat.card V / 2` (`2 * ρ(G) ≤ |V|`). -/
theorem two_mul_costNumber_le_natCard (G : SimpleGraph V) [Finite V]
    (h2 : G.IsDistinguishable 2) :
    2 * G.costNumber ≤ Nat.card V := by
  obtain ⟨S, hS, hcard⟩ := (G.isLeast_costNumber h2).1
  have hcompl : G.costNumber ≤ Sᶜ.ncard :=
    G.costNumber_le_of_isDistinguishingClass (Set.toFinite Sᶜ)
      (isDistinguishingClass_compl_iff.mpr hS)
  have hsum : S.ncard + Sᶜ.ncard = Nat.card V := Set.ncard_add_ncard_compl S
  omega

end DeterminingAndCost

/-! ### 4. Twin-Neighborhood Restriction, Complement, and Isomorphism Invariance -/

section Invariance

variable {V W C : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Automorphism of `G.induce S` extends by `id` on `Sᶜ` whenever all vertices of `S` share the
same external neighborhood `G.neighborSet h \ S`. -/
noncomputable def extendAutOfEqNeighborSetDiff (G : SimpleGraph V) (S : Set V)
    (htwin : ∀ ⦃h₁ h₂ : V⦄, h₁ ∈ S → h₂ ∈ S → G.neighborSet h₁ \ S = G.neighborSet h₂ \ S)
    (ψ : G.induce S ≃g G.induce S) : G ≃g G := by
  classical
  refine
    { toFun := fun v ↦ if hv : v ∈ S then (ψ ⟨v, hv⟩).1 else v
      invFun := fun v ↦ if hv : v ∈ S then (ψ.symm ⟨v, hv⟩).1 else v
      left_inv := fun v ↦ by
        by_cases hv : v ∈ S
        · simp [hv, (ψ ⟨v, hv⟩).2]
        · simp [hv]
      right_inv := fun v ↦ by
        by_cases hv : v ∈ S
        · simp [hv, (ψ.symm ⟨v, hv⟩).2]
        · simp [hv]
      map_rel_iff' := fun {u v} ↦ ?_ }
  change G.Adj (if hu : u ∈ S then (ψ ⟨u, hu⟩).1 else u)
      (if hv : v ∈ S then (ψ ⟨v, hv⟩).1 else v) ↔ G.Adj u v
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · simp only [dite_eq_left_of_eq_true (eq_true hu), dite_eq_left_of_eq_true (eq_true hv)]
    exact ψ.map_rel_iff (a := ⟨u, hu⟩) (b := ⟨v, hv⟩)
  · simp only [dite_eq_left_of_eq_true (eq_true hu), dite_eq_right_of_eq_false (eq_false hv)]
    have heq := htwin (ψ ⟨u, hu⟩).2 hu
    have h1 : G.Adj (ψ ⟨u, hu⟩).1 v ↔ v ∈ G.neighborSet (ψ ⟨u, hu⟩).1 \ S :=
      ⟨fun h ↦ ⟨h, hv⟩, fun h ↦ h.1⟩
    have h2 : G.Adj u v ↔ v ∈ G.neighborSet u \ S := ⟨fun h ↦ ⟨h, hv⟩, fun h ↦ h.1⟩
    rw [h1, heq, ← h2]
  · simp only [dite_eq_right_of_eq_false (eq_false hu), dite_eq_left_of_eq_true (eq_true hv)]
    have heq := htwin (ψ ⟨v, hv⟩).2 hv
    have h1 : G.Adj u (ψ ⟨v, hv⟩).1 ↔ u ∈ G.neighborSet (ψ ⟨v, hv⟩).1 \ S :=
      ⟨fun h ↦ ⟨h.symm, hu⟩, fun h ↦ h.1.symm⟩
    have h2 : G.Adj u v ↔ u ∈ G.neighborSet v \ S := ⟨fun h ↦ ⟨h.symm, hu⟩, fun h ↦ h.1.symm⟩
    rw [h1, heq, ← h2]
  · simp only [dite_eq_right_of_eq_false (eq_false hu), dite_eq_right_of_eq_false (eq_false hv)]

@[simp]
lemma extendAutOfEqNeighborSetDiff_apply_mem (S : Set V)
    (htwin : ∀ ⦃h₁ h₂ : V⦄, h₁ ∈ S → h₂ ∈ S → G.neighborSet h₁ \ S = G.neighborSet h₂ \ S)
    (ψ : G.induce S ≃g G.induce S) {v : V} (hv : v ∈ S) :
    extendAutOfEqNeighborSetDiff G S htwin ψ v = (ψ ⟨v, hv⟩).1 := by
  classical
  change (if hv' : v ∈ S then (ψ ⟨v, hv'⟩).1 else v) = _
  simp [hv]

@[simp]
lemma extendAutOfEqNeighborSetDiff_apply_notMem (S : Set V)
    (htwin : ∀ ⦃h₁ h₂ : V⦄, h₁ ∈ S → h₂ ∈ S → G.neighborSet h₁ \ S = G.neighborSet h₂ \ S)
    (ψ : G.induce S ≃g G.induce S) {v : V} (hv : v ∉ S) :
    extendAutOfEqNeighborSetDiff G S htwin ψ v = v := by
  classical
  change (if hv' : v ∈ S then (ψ ⟨v, hv'⟩).1 else v) = v
  simp [hv]

/-- If `G.neighborSet h \ S` is constant for `h ∈ S`, restricting a distinguishing coloring of `G`
to `S` yields a distinguishing coloring of `G.induce S`. -/
theorem IsDistinguishingColoring.induce {S : Set V} {c : V → C}
    (hc : G.IsDistinguishingColoring c)
    (htwin : ∀ ⦃h₁ h₂ : V⦄, h₁ ∈ S → h₂ ∈ S → G.neighborSet h₁ \ S = G.neighborSet h₂ \ S) :
    (G.induce S).IsDistinguishingColoring (c ∘ Subtype.val) := by
  intro ψ hψ
  let φ : G ≃g G := extendAutOfEqNeighborSetDiff G S htwin ψ
  have hφ : ∀ v : V, c (φ v) = c v := fun v ↦ by
    by_cases hv : v ∈ S
    · rw [extendAutOfEqNeighborSetDiff_apply_mem S htwin ψ hv]
      exact hψ ⟨v, hv⟩
    · rw [extendAutOfEqNeighborSetDiff_apply_notMem S htwin ψ hv]
  have h1 := hc φ hφ
  refine RelIso.ext fun ⟨v, hv⟩ ↦ Subtype.ext ?_
  calc (ψ ⟨v, hv⟩).1 = φ v := (extendAutOfEqNeighborSetDiff_apply_mem S htwin ψ hv).symm
    _ = v := by rw [h1]; rfl

/-- Under the twin external-neighborhood hypothesis on `S`, `d`-distinguishability passes to
`G.induce S`. -/
theorem IsDistinguishable.induce {S : Set V} {d : ℕ} (hd : G.IsDistinguishable d)
    (htwin : ∀ ⦃h₁ h₂ : V⦄, h₁ ∈ S → h₂ ∈ S → G.neighborSet h₁ \ S = G.neighborSet h₂ \ S) :
    (G.induce S).IsDistinguishable d :=
  let ⟨c, hc⟩ := hd; ⟨c ∘ Subtype.val, hc.induce htwin⟩

/-- Under the twin external-neighborhood hypothesis on `S`,
`(G.induce S).distinguishingNumber ≤ G.distinguishingNumber`. -/
theorem distinguishingNumber_induce_le [Finite V] {S : Set V}
    (htwin : ∀ ⦃h₁ h₂ : V⦄, h₁ ∈ S → h₂ ∈ S → G.neighborSet h₁ \ S = G.neighborSet h₂ \ S) :
    (G.induce S).distinguishingNumber ≤ G.distinguishingNumber :=
  (G.induce S).distinguishingNumber_le_of_isDistinguishable
    ((G.isLeast_distinguishingNumber).1.induce htwin)

/-- Sufficient condition for twin external neighborhoods: automorphisms mapping `h₁` to `h₂`
while fixing `Sᶜ` pointwise. -/
theorem eq_neighborSet_diff_of_forall_exists_aut {S : Set V}
    (htrans : ∀ ⦃h₁ h₂ : V⦄, h₁ ∈ S → h₂ ∈ S →
      ∃ φ : G ≃g G, φ h₁ = h₂ ∧ ∀ v : V, v ∉ S → φ v = v) :
    ∀ ⦃h₁ h₂ : V⦄, h₁ ∈ S → h₂ ∈ S → G.neighborSet h₁ \ S = G.neighborSet h₂ \ S := by
  intro h₁ h₂ h1 h2
  obtain ⟨φ, hmap, hfix⟩ := htrans h1 h2
  ext v
  refine ⟨fun ⟨hadj, hv⟩ ↦ ⟨?_, hv⟩, fun ⟨hadj, hv⟩ ↦ ⟨?_, hv⟩⟩
  · rw [mem_neighborSet, ← hmap, ← hfix v hv, φ.map_rel_iff]
    exact hadj
  · have : G.Adj (φ h₁) (φ v) := by simpa [hmap, hfix v hv] using hadj
    exact (φ.map_rel_iff).mp this

/-- Complement invariance of distinguishing colorings. -/
@[simp]
theorem isDistinguishingColoring_compl_iff {c : V → C} :
    Gᶜ.IsDistinguishingColoring c ↔ G.IsDistinguishingColoring c := by
  refine ⟨fun h φ hφ ↦ ?_, fun h φ hφ ↦ ?_⟩
  · exact RelIso.ext fun v ↦ DFunLike.congr_fun (h (complAut G φ) hφ) v
  · exact RelIso.ext fun v ↦ DFunLike.congr_fun (h ((complAutMulEquiv G).symm φ) hφ) v

/-- Complement invariance of `d`-distinguishability. -/
@[simp]
theorem isDistinguishable_compl_iff {d : ℕ} :
    Gᶜ.IsDistinguishable d ↔ G.IsDistinguishable d := by
  simp only [isDistinguishable_def, isDistinguishingColoring_compl_iff]

/-- Complement invariance of `distinguishingNumber`. -/
@[simp]
theorem distinguishingNumber_compl (G : SimpleGraph V) :
    Gᶜ.distinguishingNumber = G.distinguishingNumber := by
  simp only [distinguishingNumber_def, isDistinguishable_compl_iff]

/-- Complement invariance of determining sets. -/
@[simp]
theorem isDeterminingSet_compl_iff {S : Set V} :
    Gᶜ.IsDeterminingSet S ↔ G.IsDeterminingSet S := by
  refine ⟨fun h φ hφ ↦ ?_, fun h φ hφ ↦ ?_⟩
  · exact RelIso.ext fun v ↦ DFunLike.congr_fun (h (complAut G φ) hφ) v
  · exact RelIso.ext fun v ↦ DFunLike.congr_fun (h ((complAutMulEquiv G).symm φ) hφ) v

/-- Complement invariance of `determiningNumber`. -/
@[simp]
theorem determiningNumber_compl (G : SimpleGraph V) :
    Gᶜ.determiningNumber = G.determiningNumber := by
  simp only [determiningNumber_def, isDeterminingSet_compl_iff]

/-- Complement invariance of distinguishing classes. -/
@[simp]
theorem isDistinguishingClass_compl_iff' {S : Set V} :
    Gᶜ.IsDistinguishingClass S ↔ G.IsDistinguishingClass S := by
  simp only [isDistinguishingClass_def, isDistinguishingColoring_compl_iff]

/-- Complement invariance of `costNumber`. -/
@[simp]
theorem costNumber_compl (G : SimpleGraph V) : Gᶜ.costNumber = G.costNumber := by
  simp only [costNumber_def, isDistinguishingClass_compl_iff']

/-- Pulling back along a graph isomorphism preserves distinguishing colorings. -/
theorem Iso.isDistinguishingColoring_iff (e : G ≃g H) (c : W → C) :
    G.IsDistinguishingColoring (c ∘ e) ↔ H.IsDistinguishingColoring c := by
  refine ⟨fun h ψ hψ ↦ ?_, fun h φ hφ ↦ ?_⟩
  · have h1 := h (e.trans (ψ.trans e.symm)) fun v ↦ by simpa using hψ (e v)
    refine RelIso.ext fun w ↦ ?_
    simpa using e.symm.injective (DFunLike.congr_fun h1 (e.symm w))
  · have h1 := h (e.symm.trans (φ.trans e)) fun w ↦ by simpa using hφ (e.symm w)
    refine RelIso.ext fun v ↦ ?_
    exact e.injective (by simpa using DFunLike.congr_fun h1 (e v))

/-- Graph isomorphism preserves `d`-distinguishability. -/
theorem Iso.isDistinguishable_iff (e : G ≃g H) (d : ℕ) :
    G.IsDistinguishable d ↔ H.IsDistinguishable d := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ e.symm, ?_⟩,
    fun ⟨c, hc⟩ ↦ ⟨c ∘ e, (e.isDistinguishingColoring_iff c).mpr hc⟩⟩
  rw [← e.isDistinguishingColoring_iff (c ∘ e.symm)]
  convert hc
  ext v; simp

/-- Graph isomorphism preserves `distinguishingNumber`. -/
theorem Iso.distinguishingNumber_eq (e : G ≃g H) :
    G.distinguishingNumber = H.distinguishingNumber := by
  simp only [distinguishingNumber_def, e.isDistinguishable_iff]

/-- Graph isomorphism preserves determining sets. -/
theorem Iso.isDeterminingSet_iff (e : G ≃g H) (S : Set V) :
    H.IsDeterminingSet (e '' S) ↔ G.IsDeterminingSet S := by
  refine ⟨fun h φ hφ ↦ ?_, fun h ψ hψ ↦ ?_⟩
  · have h1 := h (e.symm.trans (φ.trans e)) fun w ⟨v, hv, hvw⟩ ↦ by
      subst hvw; simp [hφ v hv]
    exact RelIso.ext fun v ↦ e.injective (by simpa using DFunLike.congr_fun h1 (e v))
  · have h1 := h (e.trans (ψ.trans e.symm)) fun v hv ↦ by
      simpa using congrArg e.symm (hψ (e v) ⟨v, hv, rfl⟩)
    exact RelIso.ext fun w ↦ e.symm.injective (by simpa using DFunLike.congr_fun h1 (e.symm w))

/-- Graph isomorphism preserves `determiningNumber`. -/
theorem Iso.determiningNumber_eq (e : G ≃g H) :
    G.determiningNumber = H.determiningNumber := by
  have hset : {n : ℕ | ∃ S : Set V, G.IsDeterminingSet S ∧ S.Finite ∧ S.ncard = n} =
      {n : ℕ | ∃ T : Set W, H.IsDeterminingSet T ∧ T.Finite ∧ T.ncard = n} := by
    ext n
    refine ⟨fun ⟨S, hS, hfin, hc⟩ ↦ ⟨e '' S, (e.isDeterminingSet_iff S).mpr hS, hfin.image e,
      by rw [Set.ncard_image_of_injective S e.injective, hc]⟩, fun ⟨T, hT, hfin, hc⟩ ↦ ?_⟩
    refine ⟨e.symm '' T, (e.isDeterminingSet_iff (e.symm '' T)).mp ?_, hfin.image e.symm,
      by rw [Set.ncard_image_of_injective T e.symm.injective, hc]⟩
    simpa [Set.image_image] using hT
  simp only [determiningNumber_def, hset]

/-- Graph isomorphism preserves distinguishing classes. -/
theorem Iso.isDistinguishingClass_iff (e : G ≃g H) (S : Set V) :
    H.IsDistinguishingClass (e '' S) ↔ G.IsDistinguishingClass S := by
  rw [isDistinguishingClass_iff_setImage, isDistinguishingClass_iff_setImage]
  refine ⟨fun h φ hφ ↦ ?_, fun h ψ hψ ↦ ?_⟩
  · have him : (e.symm.trans (φ.trans e)) '' (e '' S) = e '' S := by
      ext w
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨φ v, hφ ▸ ⟨v, hv, rfl⟩, by simp⟩
      · rintro ⟨v, hv, rfl⟩
        have hmem : v ∈ φ '' S := hφ.symm ▸ hv
        obtain ⟨u, hu, rfl⟩ := hmem
        exact ⟨e u, ⟨u, hu, rfl⟩, by simp⟩
    exact RelIso.ext fun v ↦ e.injective (by simpa using DFunLike.congr_fun (h _ him) (e v))
  · have him : (e.trans (ψ.trans e.symm)) '' S = S := by
      ext v
      refine ⟨?_, ?_⟩
      · rintro ⟨u, hu, rfl⟩
        have hmem : ψ (e u) ∈ e '' S :=
          hψ ▸ (⟨e u, ⟨u, hu, rfl⟩, rfl⟩ : ψ (e u) ∈ ψ '' (e '' S))
        obtain ⟨w, hw, hwe⟩ := hmem
        simpa [← hwe] using hw
      · intro hv
        have hmem : e v ∈ ψ '' (e '' S) :=
          hψ.symm ▸ (⟨v, hv, rfl⟩ : e v ∈ e '' S)
        obtain ⟨_, ⟨u, hu, rfl⟩, hwe⟩ := hmem
        exact ⟨u, hu, by simp [hwe]⟩
    exact RelIso.ext fun w ↦
      e.symm.injective (by simpa using DFunLike.congr_fun (h _ him) (e.symm w))

/-- Graph isomorphism preserves `costNumber`. -/
theorem Iso.costNumber_eq (e : G ≃g H) :
    G.costNumber = H.costNumber := by
  have hset : {n : ℕ | ∃ S : Set V, G.IsDistinguishingClass S ∧ S.Finite ∧ S.ncard = n} =
      {n : ℕ | ∃ T : Set W, H.IsDistinguishingClass T ∧ T.Finite ∧ T.ncard = n} := by
    ext n
    refine ⟨fun ⟨S, hS, hfin, hc⟩ ↦ ⟨e '' S, (e.isDistinguishingClass_iff S).mpr hS, hfin.image e,
      by rw [Set.ncard_image_of_injective S e.injective, hc]⟩, fun ⟨T, hT, hfin, hc⟩ ↦ ?_⟩
    refine ⟨e.symm '' T, (e.isDistinguishingClass_iff (e.symm '' T)).mp ?_, hfin.image e.symm,
      by rw [Set.ncard_image_of_injective T e.symm.injective, hc]⟩
    simpa [Set.image_image] using hT
  simp only [costNumber_def, hset]

end Invariance

/-! ### 5. Canonical Graph Families and Non-Vacuity Benchmarks -/

section Benchmarks

/-- A coloring of the complete graph `⊤ : SimpleGraph V` is distinguishing iff it is injective. -/
theorem isDistinguishingColoring_top_iff {V C : Type*} (c : V → C) :
    (⊤ : SimpleGraph V).IsDistinguishingColoring c ↔ Function.Injective c := by
  classical
  refine ⟨fun h u v huv ↦ by_contra fun hne ↦ ?_, fun hinj φ hφ ↦ RelIso.ext fun v ↦ hinj (hφ v)⟩
  let φ : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph V) :=
    { toEquiv := Equiv.swap u v, map_rel_iff' := by simp }
  have hfix : ∀ w : V, c (φ w) = c w := fun w ↦ by
    by_cases hwu : w = u
    · subst hwu; simp [φ, huv.symm]
    · by_cases hwv : w = v
      · subst hwv; simp [φ, huv]
      · simp [φ, Equiv.swap_apply_of_ne_of_ne hwu hwv]
  exact hne (by simpa [φ] using (DFunLike.congr_fun (h φ hfix) u).symm)

/-- The distinguishing number of the complete graph `⊤` on a finite type `V` equals
`Nat.card V`. -/
@[simp]
theorem distinguishingNumber_top (V : Type*) [Finite V] :
    (⊤ : SimpleGraph V).distinguishingNumber = Nat.card V := by
  apply le_antisymm (⊤ : SimpleGraph V).distinguishingNumber_le_natCard
  obtain ⟨c, hc⟩ := ((⊤ : SimpleGraph V).isLeast_distinguishingNumber).1
  simpa using Nat.card_le_card_of_injective c ((isDistinguishingColoring_top_iff c).mp hc)

/-- A subset `S` is a determining set of `⊤ : SimpleGraph V` iff `Sᶜ` has at most one element. -/
theorem isDeterminingSet_top_iff {V : Type*} (S : Set V) :
    (⊤ : SimpleGraph V).IsDeterminingSet S ↔ Sᶜ.Subsingleton := by
  classical
  refine ⟨fun h u hu v hv ↦ by_contra fun huv ↦ ?_, fun hsub φ hφ ↦ RelIso.ext fun v ↦ ?_⟩
  · let φ : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph V) :=
      { toEquiv := Equiv.swap u v, map_rel_iff' := by simp }
    have hfix : ∀ w ∈ S, φ w = w := fun w hw ↦
      Equiv.swap_apply_of_ne_of_ne (fun hwu ↦ hu (hwu ▸ hw)) (fun hwv ↦ hv (hwv ▸ hw))
    exact huv (by simpa [φ] using (DFunLike.congr_fun (h φ hfix) u).symm)
  · by_cases hv : v ∈ S
    · exact hφ v hv
    · have hfv : φ v ∉ S := fun hin ↦ hv ((φ.injective (hφ (φ v) hin)) ▸ hin)
      exact hsub hfv hv

/-- The determining number of the complete graph `⊤` on a finite type `V` equals
`Nat.card V - 1`. -/
@[simp]
theorem determiningNumber_top (V : Type*) [Finite V] :
    (⊤ : SimpleGraph V).determiningNumber = Nat.card V - 1 := by
  classical
  by_cases hne : IsEmpty V
  · rw [Nat.card_of_isEmpty, Nat.zero_sub]
    exact Nat.eq_zero_of_le_zero <| by
      simpa using (⊤ : SimpleGraph V).determiningNumber_le_of_isDeterminingSet
        Set.finite_empty fun _ _ ↦ RelIso.ext fun v ↦ isEmptyElim v
  rw [not_isEmpty_iff] at hne
  obtain ⟨v₀⟩ := hne
  apply le_antisymm
  · have hdet : (⊤ : SimpleGraph V).IsDeterminingSet ({v₀}ᶜ : Set V) :=
      (isDeterminingSet_top_iff _).mpr (by simp [Set.subsingleton_singleton])
    have hsum := Set.ncard_add_ncard_compl ({v₀} : Set V)
    rw [Set.ncard_singleton] at hsum
    have hcard : ({v₀}ᶜ : Set V).ncard = Nat.card V - 1 := by omega
    simpa [hcard] using (⊤ : SimpleGraph V).determiningNumber_le_of_isDeterminingSet
      (Set.toFinite _) hdet
  · obtain ⟨S, hS, hcard⟩ := ((⊤ : SimpleGraph V).isLeast_determiningNumber).1
    have hsub := (isDeterminingSet_top_iff S).mp hS
    have hcle : Sᶜ.ncard ≤ 1 := (Set.ncard_le_one (Set.toFinite Sᶜ)).mpr fun _ ha _ hb ↦ hsub ha hb
    have hsum : S.ncard + Sᶜ.ncard = Nat.card V := Set.ncard_add_ncard_compl S
    omega

private def swapFin2 : Equiv.Perm (Fin 2) where
  toFun | 0 => 1 | 1 => 0
  invFun | 0 => 1 | 1 => 0
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private def twoK2SwapL : twoK2Graph ≃g twoK2Graph :=
  { toEquiv := Equiv.sumCongr swapFin2 (Equiv.refl (Fin 2))
    map_rel_iff' {x y} := by
      rcases x with u | u <;> rcases y with v | v <;> fin_cases u <;> fin_cases v <;>
        simp [twoK2Graph_def, swapFin2] }

private def twoK2SwapR : twoK2Graph ≃g twoK2Graph :=
  { toEquiv := Equiv.sumCongr (Equiv.refl (Fin 2)) swapFin2
    map_rel_iff' {x y} := by
      rcases x with u | u <;> rcases y with v | v <;> fin_cases u <;> fin_cases v <;>
        simp [twoK2Graph_def, swapFin2] }

private def twoK2SwapSides : twoK2Graph ≃g twoK2Graph :=
  { toEquiv := Equiv.sumComm (Fin 2) (Fin 2)
    map_rel_iff' {x y} := by
      rcases x with u | u <;> rcases y with v | v <;> simp [twoK2Graph_def] }

/-- `2K₂` is not `2`-distinguishable. -/
theorem not_isDistinguishable_twoK2Graph_two : ¬ twoK2Graph.IsDistinguishable 2 := by
  rintro ⟨c, hc⟩
  let φcross : twoK2Graph ≃g twoK2Graph := (twoK2SwapL.trans twoK2SwapR).trans twoK2SwapSides
  have h01 : c (.inl 0) ≠ c (.inl 1) := fun heq ↦ by
    have h1 := hc twoK2SwapL fun v ↦ by
      rcases v with u | u <;> fin_cases u <;> simp [twoK2SwapL, swapFin2, heq]
    exact absurd (DFunLike.congr_fun h1 (.inl 0)) (by decide)
  have h23 : c (.inr 0) ≠ c (.inr 1) := fun heq ↦ by
    have h1 := hc twoK2SwapR fun v ↦ by
      rcases v with u | u <;> fin_cases u <;> simp [twoK2SwapR, swapFin2, heq]
    exact absurd (DFunLike.congr_fun h1 (.inr 0)) (by decide)
  have hs : ¬ (c (.inl 0) = c (.inr 0) ∧ c (.inl 1) = c (.inr 1)) := fun ⟨h02, h13⟩ ↦ by
    have h1 := hc twoK2SwapSides fun v ↦ by
      rcases v with u | u <;> fin_cases u <;> simp [twoK2SwapSides, h02, h13]
    exact absurd (DFunLike.congr_fun h1 (.inl 0)) (by decide)
  have hcr : ¬ (c (.inl 0) = c (.inr 1) ∧ c (.inl 1) = c (.inr 0)) := fun ⟨h03, h12⟩ ↦ by
    have h1 := hc φcross fun v ↦ by
      rcases v with u | u <;> fin_cases u <;>
        simp [φcross, twoK2SwapL, twoK2SwapR, twoK2SwapSides, swapFin2, h03, h12]
    exact absurd (DFunLike.congr_fun h1 (.inl 0)) (by decide)
  have h0lt := (c (.inl 0)).isLt
  have h1lt := (c (.inl 1)).isLt
  have h2lt := (c (.inr 0)).isLt
  have h3lt := (c (.inr 1)).isLt
  simp only [Fin.ext_iff, ne_eq, not_and] at h01 h23 hs hcr
  omega

/-- The distinguishing number of `2K₂` equals `3`. -/
@[simp]
theorem distinguishingNumber_twoK2Graph : twoK2Graph.distinguishingNumber = 3 := by
  have hle : twoK2Graph.distinguishingNumber ≤ 3 := by
    let c : Fin 2 ⊕ Fin 2 → Fin 3
      | .inl 0 => 0 | .inl 1 => 1 | .inr 0 => 0 | .inr 1 => 2
    refine twoK2Graph.distinguishingNumber_le_of_isDistinguishingColoring (c := c) fun φ hφ ↦ ?_
    have h1 : φ (.inl 1) = .inl 1 := by
      have hc1 : c (φ (.inl 1)) = 1 := hφ (.inl 1)
      generalize h : φ (.inl 1) = x at hc1
      rcases x with u | u <;> fin_cases u <;> simp_all [c]
    have h3 : φ (.inr 1) = .inr 1 := by
      have hc3 : c (φ (.inr 1)) = 2 := hφ (.inr 1)
      generalize h : φ (.inr 1) = x at hc3
      rcases x with u | u <;> fin_cases u <;> simp_all [c]
    have h0 : φ (.inl 0) = .inl 0 := by
      have hadj : twoK2Graph.Adj (φ (.inl 0)) (.inl 1) := by
        simpa [h1] using φ.map_adj_iff.mpr (by decide : twoK2Graph.Adj (.inl 0) (.inl 1))
      generalize h : φ (.inl 0) = x at hadj
      rcases x with u | u <;> fin_cases u <;> simp_all
    have h2 : φ (.inr 0) = .inr 0 := by
      have hadj : twoK2Graph.Adj (φ (.inr 0)) (.inr 1) := by
        simpa [h3] using φ.map_adj_iff.mpr (by decide : twoK2Graph.Adj (.inr 0) (.inr 1))
      generalize h : φ (.inr 0) = x at hadj
      rcases x with u | u <;> fin_cases u <;> simp_all
    refine RelIso.ext fun v ↦ ?_
    rcases v with u | u <;> fin_cases u <;> assumption
  have hgt : 2 < twoK2Graph.distinguishingNumber := by
    by_contra h
    exact not_isDistinguishable_twoK2Graph_two
      (twoK2Graph.distinguishingNumber_le_iff.mp (by omega))
  omega

/-- `C₄` is not `2`-distinguishable. -/
theorem not_isDistinguishable_cycleGraph_four_two : ¬ (cycleGraph 4).IsDistinguishable 2 := by
  intro h
  have hcompl : (cycleGraph 4)ᶜ.IsDistinguishable 2 := isDistinguishable_compl_iff.mpr h
  exact not_isDistinguishable_twoK2Graph_two
    ((twoK2GraphIsoComplCycleFour.isDistinguishable_iff 2).mpr hcompl)

/-- The distinguishing number of `C₄` equals `3`. -/
@[simp]
theorem distinguishingNumber_cycleGraph_four : (cycleGraph 4).distinguishingNumber = 3 := by
  rw [← distinguishingNumber_compl, ← twoK2GraphIsoComplCycleFour.distinguishingNumber_eq]
  exact distinguishingNumber_twoK2Graph

private def cycleFiveRot (k : Fin 5) : cycleGraph 5 ≃g cycleGraph 5 :=
  { toEquiv := Equiv.addRight k
    map_rel_iff' := by simp [cycleGraph_adj] }

private def cycleFiveNeg : cycleGraph 5 ≃g cycleGraph 5 :=
  { toEquiv := Equiv.neg (Fin 5)
    map_rel_iff' {a b} := by
      simp only [cycleGraph_adj, Equiv.neg_apply, neg_sub_neg]
      exact or_comm }

private lemma bool5_refl_symm (b₀ b₁ b₂ b₃ b₄ : Bool) :
    (b₁ = b₄ ∧ b₂ = b₃) ∨ (b₂ = b₀ ∧ b₃ = b₄) ∨ (b₃ = b₁ ∧ b₄ = b₀) ∨
      (b₄ = b₂ ∧ b₀ = b₁) ∨ (b₀ = b₃ ∧ b₁ = b₂) := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> simp

/-- `C₅` is not `2`-distinguishable. -/
theorem not_isDistinguishable_cycleGraph_five_two : ¬ (cycleGraph 5).IsDistinguishable 2 := by
  rintro ⟨c, hc⟩
  have hfin : ∀ i j : Fin 5, (c i == 0) = (c j == 0) → c i = c j := fun i j hij ↦ by
    have hi := (c i).isLt
    have hj := (c j).isLt
    by_cases hi0 : c i = 0 <;> by_cases hj0 : c j = 0
    · exact hi0.trans hj0.symm
    · simp [hi0, hj0] at hij
    · simp [hi0, hj0] at hij
    · have hiv : (c i).1 = 1 := by
        have : (c i).1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        omega
      have hjv : (c j).1 = 1 := by
        have : (c j).1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        omega
      exact Fin.ext (hiv.trans hjv.symm)
  have hk_ex : ∃ k : Fin 5, c (1 + k) = c (4 + k) ∧ c (2 + k) = c (3 + k) := by
    rcases bool5_refl_symm (c 0 == 0) (c 1 == 0) (c 2 == 0) (c 3 == 0) (c 4 == 0) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨0, hfin 1 4 h1, hfin 2 3 h2⟩
    · exact ⟨1, hfin 2 0 h1, hfin 3 4 h2⟩
    · exact ⟨2, hfin 3 1 h1, hfin 4 0 h2⟩
    · exact ⟨3, hfin 4 2 h1, hfin 0 1 h2⟩
    · exact ⟨4, hfin 0 3 h1, hfin 1 2 h2⟩
  obtain ⟨k, hk1, hk2⟩ := hk_ex
  let ψ : cycleGraph 5 ≃g cycleGraph 5 :=
    (cycleFiveRot (-k)).trans (cycleFiveNeg.trans (cycleFiveRot k))
  have hpsi : ∀ j : Fin 5, ψ (j + k) = -j + k := fun j ↦ by
    change -(j + k + -k) + k = -j + k
    rw [add_neg_cancel_right]
  have hfix : ∀ v : Fin 5, c (ψ v) = c v := fun v ↦ by
    obtain ⟨j, rfl⟩ : ∃ j : Fin 5, v = j + k := ⟨v - k, by simp⟩
    rw [hpsi j]
    fin_cases j
    · simp
    · dsimp only; exact hk1.symm
    · dsimp only; exact hk2.symm
    · dsimp only; exact hk2
    · dsimp only; exact hk1
  have hneq : ψ (1 + k) ≠ 1 + k := fun h ↦ by
    rw [hpsi 1, show (-1 : Fin 5) = 4 from rfl] at h
    exact absurd (add_right_cancel h) (by decide)
  exact hneq (DFunLike.congr_fun (hc ψ hfix) (1 + k))

/-- The distinguishing number of `C₅` equals `3`. -/
@[simp]
theorem distinguishingNumber_cycleGraph_five : (cycleGraph 5).distinguishingNumber = 3 := by
  have hle : (cycleGraph 5).distinguishingNumber ≤ 3 := by
    let c : Fin 5 → Fin 3 := ![0, 1, 1, 2, 2]
    refine (cycleGraph 5).distinguishingNumber_le_of_isDistinguishingColoring (c := c) fun φ hφ ↦ ?_
    have h0 : φ 0 = 0 := by
      have hc0 : c (φ 0) = 0 := hφ 0
      generalize h : φ 0 = x at hc0; fin_cases x <;> simp_all [c]
    have h14 : φ 1 = 1 ∨ φ 1 = 4 := by
      have hadj : (cycleGraph 5).Adj 0 (φ 1) := by
        simpa [h0] using φ.map_adj_iff.mpr (by decide : (cycleGraph 5).Adj 0 1)
      generalize h : φ 1 = x at hadj
      fin_cases x <;> try exact Or.inl rfl
      · exact absurd hadj (by decide)
      · exact absurd hadj (by decide)
      · exact absurd hadj (by decide)
      · exact Or.inr rfl
    have h1 : φ 1 = 1 := by
      have hc1 : c (φ 1) = 1 := hφ 1
      rcases h14 with h14 | h14 <;> simp_all [c]
    have h2 : φ 2 = 2 := by
      have hadj : (cycleGraph 5).Adj 1 (φ 2) := by
        simpa [h1] using φ.map_adj_iff.mpr (by decide : (cycleGraph 5).Adj 1 2)
      have hne : φ 2 ≠ 0 := fun h20 ↦ absurd (φ.injective (h20.trans h0.symm)) (by decide)
      revert hadj hne; generalize φ 2 = x; intro hadj hne
      fin_cases x <;> first | rfl | exact absurd rfl hne | exact absurd hadj (by decide)
    have h3 : φ 3 = 3 := by
      have hadj : (cycleGraph 5).Adj 2 (φ 3) := by
        simpa [h2] using φ.map_adj_iff.mpr (by decide : (cycleGraph 5).Adj 2 3)
      have hne : φ 3 ≠ 1 := fun h31 ↦ absurd (φ.injective (h31.trans h1.symm)) (by decide)
      revert hadj hne; generalize φ 3 = x; intro hadj hne
      fin_cases x <;> first | rfl | exact absurd rfl hne | exact absurd hadj (by decide)
    have h4 : φ 4 = 4 := by
      have hadj : (cycleGraph 5).Adj 3 (φ 4) := by
        simpa [h3] using φ.map_adj_iff.mpr (by decide : (cycleGraph 5).Adj 3 4)
      have hne : φ 4 ≠ 2 := fun h42 ↦ absurd (φ.injective (h42.trans h2.symm)) (by decide)
      revert hadj hne; generalize φ 4 = x; intro hadj hne
      fin_cases x <;> first | rfl | exact absurd rfl hne | exact absurd hadj (by decide)
    refine RelIso.ext fun v ↦ by fin_cases v <;> assumption
  have hgt : 2 < (cycleGraph 5).distinguishingNumber := by
    by_contra h
    exact not_isDistinguishable_cycleGraph_five_two
      ((cycleGraph 5).distinguishingNumber_le_iff.mp (by omega))
  omega

private lemma pathGraph_aut_eq_id_of_fix_zero {n : ℕ} (φ : pathGraph n ≃g pathGraph n)
    (h0 : ∀ hlt : 0 < n, φ ⟨0, hlt⟩ = ⟨0, hlt⟩) : φ = 1 := by
  suffices h : ∀ k (hk : k < n), (φ ⟨k, hk⟩).1 = k from
    RelIso.ext fun i ↦ Fin.ext (h i.1 i.2)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rcases k with _ | _ | m
    · exact congrArg Fin.val (h0 hk)
    · change (φ ⟨1, hk⟩).1 = 1
      have hadj : (pathGraph n).Adj ⟨0, Nat.zero_lt_of_lt hk⟩ ⟨1, hk⟩ := by
        simp [pathGraph_adj]
      have hadj' := φ.map_adj_iff.mpr hadj
      rw [h0 (Nat.zero_lt_of_lt hk), pathGraph_adj] at hadj'
      change 0 + 1 = (φ ⟨1, hk⟩).1 ∨ (φ ⟨1, hk⟩).1 + 1 = 0 at hadj'
      omega
    · change (φ ⟨m + 2, hk⟩).1 = m + 2
      have hm1 : m + 1 < n := Nat.lt_of_succ_lt hk
      have hm0 : m < n := Nat.lt_of_succ_lt hm1
      have hadj : (pathGraph n).Adj ⟨m + 1, hm1⟩ ⟨m + 2, hk⟩ := by simp [pathGraph_adj]
      have hadj' := φ.map_adj_iff.mpr hadj
      have ihm1 : (φ ⟨m + 1, hm1⟩).1 = m + 1 := ih (m + 1) (Nat.lt_succ_self _) hm1
      have ihm0 : (φ ⟨m, hm0⟩).1 = m := ih m (by omega) hm0
      rw [pathGraph_adj] at hadj'
      have heq : (φ ⟨m + 2, hk⟩).1 = m + 2 ∨ (φ ⟨m + 2, hk⟩).1 = m := by omega
      rcases heq with hsucc | hprev
      · exact hsucc
      · have hφ : φ ⟨m + 2, hk⟩ = φ ⟨m, hm0⟩ := Fin.ext (hprev.trans ihm0.symm)
        have hval := congrArg Fin.val (φ.injective hφ)
        simp at hval

private lemma pathGraph_aut_zero_eq_zero_or_last {n : ℕ} (hn : 2 ≤ n)
    (φ : pathGraph n ≃g pathGraph n) :
    (φ ⟨0, by omega⟩).1 = 0 ∨ (φ ⟨0, by omega⟩).1 = n - 1 := by
  by_contra hmid
  push Not at hmid
  set j := (φ ⟨0, by omega⟩).1
  have hjn : j < n := (φ ⟨0, by omega⟩).2
  have hj_ne0 : j ≠ 0 := hmid.1
  have hj_nelast : j ≠ n - 1 := hmid.2
  have hj_pos : 0 < j := Nat.pos_of_ne_zero hj_ne0
  have hj_lt : j + 1 < n := by omega
  have hadj_prev : (pathGraph n).Adj (φ ⟨0, by omega⟩) ⟨j - 1, by omega⟩ := by
    simp [pathGraph_adj, j]; omega
  have hadj_next : (pathGraph n).Adj (φ ⟨0, by omega⟩) ⟨j + 1, hj_lt⟩ := by
    simp [pathGraph_adj, j]
  have h1 : (pathGraph n).Adj ⟨0, by omega⟩ (φ.symm ⟨j - 1, by omega⟩) := by
    simpa using φ.symm.map_adj_iff.mpr hadj_prev
  have h2 : (pathGraph n).Adj ⟨0, by omega⟩ (φ.symm ⟨j + 1, hj_lt⟩) := by
    simpa using φ.symm.map_adj_iff.mpr hadj_next
  rw [pathGraph_adj] at h1 h2
  have hv1 : (φ.symm ⟨j - 1, by omega⟩).1 = 1 := by simp only at h1; omega
  have hv2 : (φ.symm ⟨j + 1, hj_lt⟩).1 = 1 := by simp only at h2; omega
  have hval := congrArg Fin.val (φ.symm.injective (Fin.ext (hv1.trans hv2.symm)))
  simp only at hval
  omega

/-- Every automorphism of `pathGraph n` (`n ≥ 2`) is either `1` or the path reversal. -/
theorem pathGraph_aut_eq_one_or_rev {n : ℕ} (hn : 2 ≤ n) (φ : pathGraph n ≃g pathGraph n) :
    φ = 1 ∨ φ = TauCeti.pathGraphRevIso n := by
  rcases pathGraph_aut_zero_eq_zero_or_last hn φ with h0 | hlast
  · exact Or.inl (pathGraph_aut_eq_id_of_fix_zero φ fun _ ↦ Fin.ext h0)
  · right
    have hcomp : φ.trans (TauCeti.pathGraphRevIso n) = 1 := by
      refine pathGraph_aut_eq_id_of_fix_zero (φ.trans (TauCeti.pathGraphRevIso n)) fun _ ↦ ?_
      refine Fin.ext ?_
      simp [TauCeti.pathGraphRevIso_apply, Fin.val_rev, hlast]
      omega
    refine RelIso.ext fun v ↦ ?_
    have hrev : TauCeti.pathGraphRevIso n (φ v) = v := DFunLike.congr_fun hcomp v
    have hinv : TauCeti.pathGraphRevIso n (TauCeti.pathGraphRevIso n v) = v := by
      simp [TauCeti.pathGraphRevIso_apply]
    exact (TauCeti.pathGraphRevIso n).injective (hrev.trans hinv.symm)

/-- The distinguishing number of `pathGraph n` (`n ≥ 2`) equals `2`. -/
theorem distinguishingNumber_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).distinguishingNumber = 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  apply le_antisymm
  · let c : Fin n → Fin 2 := fun v ↦ if v.1 = 0 then 0 else 1
    refine (pathGraph n).distinguishingNumber_le_of_isDistinguishingColoring (c := c) fun φ hφ ↦ ?_
    rcases pathGraph_aut_eq_one_or_rev hn φ with rfl | hrev
    · rfl
    · have h0 := hφ ⟨0, by omega⟩
      rw [hrev] at h0
      simp only [TauCeti.pathGraphRevIso_apply, c, Fin.val_rev] at h0
      have hval := congrArg Fin.val h0
      split_ifs at hval <;> omega
  · exact (pathGraph n).two_le_distinguishingNumber_of_nontrivial_aut
      ⟨⟨1, TauCeti.pathGraphRevIso n, fun h ↦ by
        have hval := congrArg Fin.val (DFunLike.congr_fun h ⟨0, by omega⟩)
        simp [TauCeti.pathGraphRevIso_apply, Fin.val_rev] at hval
        omega⟩⟩

/-- The determining number of `pathGraph n` (`n ≥ 2`) equals `1`. -/
theorem determiningNumber_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).determiningNumber = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  apply le_antisymm
  · refine le_trans ((pathGraph n).determiningNumber_le_of_isDeterminingSet
      (S := {⟨0, by omega⟩}) (Set.finite_singleton _) fun φ hφ ↦ ?_) (by simp)
    rcases pathGraph_aut_eq_one_or_rev hn φ with rfl | hrev
    · rfl
    · have h0 := congrArg Fin.val (hφ ⟨0, by omega⟩ rfl)
      rw [hrev] at h0
      simp [TauCeti.pathGraphRevIso_apply, Fin.val_rev] at h0
      omega
  · by_contra hlt
    have h0 : (pathGraph n).determiningNumber = 0 := by omega
    obtain ⟨S, hS, hcard⟩ := h0 ▸ ((pathGraph n).isLeast_determiningNumber).1
    have hS0 : S = ∅ := (Set.ncard_eq_zero (Set.toFinite S)).mp hcard
    have h1 := hS (TauCeti.pathGraphRevIso n) fun _ hv ↦
      False.elim (by rw [hS0] at hv; exact hv)
    have hval := congrArg Fin.val (DFunLike.congr_fun h1 ⟨0, by omega⟩)
    simp [TauCeti.pathGraphRevIso_apply, Fin.val_rev] at hval
    omega

/-- The cost number of `pathGraph n` (`n ≥ 2`) equals `1`. -/
theorem costNumber_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).costNumber = 1 := by
  have h2 : (pathGraph n).IsDistinguishable 2 :=
    (pathGraph n).distinguishingNumber_le_iff.mp (by rw [distinguishingNumber_pathGraph hn])
  apply le_antisymm
  · refine le_trans ((pathGraph n).costNumber_le_of_isDistinguishingClass
      (S := {⟨0, by omega⟩}) (Set.finite_singleton _) ?_) (by simp)
    rw [isDistinguishingClass_iff_setImage]
    intro φ hφ
    rcases pathGraph_aut_eq_one_or_rev hn φ with rfl | hrev
    · rfl
    · have him : φ ⟨0, by omega⟩ ∈ ({⟨0, by omega⟩} : Set (Fin n)) :=
        hφ ▸ ⟨⟨0, by omega⟩, rfl, rfl⟩
      have h0 : (φ ⟨0, by omega⟩).1 = 0 := congrArg Fin.val (Set.mem_singleton_iff.mp him)
      rw [hrev] at h0
      simp [TauCeti.pathGraphRevIso_apply, Fin.val_rev] at h0
      omega
  · rw [← determiningNumber_pathGraph hn]
    exact (pathGraph n).determiningNumber_le_costNumber h2

/-- A rigid graph on `Fin 6` has distinguishing number `1`. -/
@[simp]
theorem distinguishingNumber_rigidSixGraph : rigidSixGraph.distinguishingNumber = 1 :=
  (rigidSixGraph.distinguishingNumber_eq_one_iff).mpr inferInstance

/-- A rigid graph on `Fin 6` has determining number `0`. -/
@[simp]
theorem determiningNumber_rigidSixGraph : rigidSixGraph.determiningNumber = 0 :=
  Nat.eq_zero_of_le_zero <| by
    simpa using rigidSixGraph.determiningNumber_le_of_isDeterminingSet Set.finite_empty
      fun φ _ ↦ rigidSixGraph_aut_eq_one φ

/-- A rigid graph on `Fin 6` has cost number `0`. -/
@[simp]
theorem costNumber_rigidSixGraph : rigidSixGraph.costNumber = 0 :=
  Nat.eq_zero_of_le_zero <| by
    simpa using rigidSixGraph.costNumber_le_of_isDistinguishingClass Set.finite_empty
      (isDistinguishingClass_iff_setImage.mpr fun φ _ ↦ rigidSixGraph_aut_eq_one φ)

end Benchmarks

end SimpleGraph
