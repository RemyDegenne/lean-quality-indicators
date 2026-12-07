module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Biconvex Sets and Slice Geometry

This module develops the slice geometry and closure properties of biconvex sets on product spaces
`E × F`:

1. **Biconvex slices and predicates**: `PaperLib.Set.biconvexSliceLeft`,
   `PaperLib.Set.biconvexSliceRight`, `PaperLib.Set.IsBiconvexOn` relative to `(X, Y)`, and global
   `PaperLib.Set.IsBiconvex` on `E × F`.
2. **Convexity and intersection closure**: `PaperLib.Set.Convex.isBiconvexOn_of_subset`,
   `PaperLib.Set.Convex.prod_isBiconvexOn`, `PaperLib.Set.IsBiconvexOn.inter`, nonempty-indexed
   `PaperLib.Set.IsBiconvexOn.iInter` / `PaperLib.Set.IsBiconvexOn.sInter`, and arbitrary
   intersections for `PaperLib.Set.IsBiconvex`.
3. **Nontrivial geometric and empty-intersection witnesses**: `PaperLib.Set.biconvexQuadrants` in
   `ℝ × ℝ` is biconvex yet neither convex nor connected, and
   `PaperLib.Set.not_isBiconvexOn_sInter_empty` shows why bounded-domain intersections guard against
   empty collections.

## Main declarations

- `PaperLib.Set.biconvexSliceLeft`, `PaperLib.Set.biconvexSliceRight`,
  `PaperLib.Set.IsBiconvexOn`, `PaperLib.Set.IsBiconvex`.
- `PaperLib.Set.isBiconvexOn_iff_subset_and_isBiconvex`,
  `PaperLib.Set.Convex.isBiconvexOn_of_subset`, `PaperLib.Set.Convex.prod_isBiconvexOn`,
  `PaperLib.Set.IsBiconvexOn.iInter`, `PaperLib.Set.IsBiconvex.iInter`.
- `PaperLib.Set.biconvexQuadrants`, `PaperLib.Set.isBiconvex_biconvexQuadrants`,
  `PaperLib.Set.not_convex_biconvexQuadrants`, `PaperLib.Set.not_isConnected_biconvexQuadrants`.

## References

- J. Gorski, F. Pfeuffer, and K. Klamroth, *Biconvex sets and optimization with biconvex
  functions: a survey and extensions*, Mathematical Methods of Operations Research (2007),
  doi:10.1007/s00186-007-0161-1.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  doi:10.1515/9781400873173.
-/

public section

namespace PaperLib.Set

/-! ### Biconvex slices and predicates -/

section Slices
variable {E F : Type*}

/-- Left slice of `B ⊆ E × F` relative to `X : Set E` at fixed `y : F`, namely
`{x ∈ X | (x, y) ∈ B}`. -/
@[expose] def biconvexSliceLeft (B : Set (E × F)) (X : Set E) (y : F) : Set E :=
  {x ∈ X | (x, y) ∈ B}

/-- Definitional equality for `PaperLib.Set.biconvexSliceLeft`. -/
lemma biconvexSliceLeft_def (B : Set (E × F)) (X : Set E) (y : F) :
    biconvexSliceLeft B X y = {x ∈ X | (x, y) ∈ B} := rfl

/-- Membership characterization for `PaperLib.Set.biconvexSliceLeft`. -/
@[grind =] lemma mem_biconvexSliceLeft_iff {B : Set (E × F)} {X : Set E} {y : F}
    {x : E} : x ∈ biconvexSliceLeft B X y ↔ x ∈ X ∧ (x, y) ∈ B := .rfl

/-- Right slice of `B ⊆ E × F` relative to `Y : Set F` at fixed `x : E`, namely
`{y ∈ Y | (x, y) ∈ B}`. -/
@[expose] def biconvexSliceRight (B : Set (E × F)) (Y : Set F) (x : E) : Set F :=
  {y ∈ Y | (x, y) ∈ B}

/-- Definitional equality for `PaperLib.Set.biconvexSliceRight`. -/
lemma biconvexSliceRight_def (B : Set (E × F)) (Y : Set F) (x : E) :
    biconvexSliceRight B Y x = {y ∈ Y | (x, y) ∈ B} := rfl

/-- Membership characterization for `PaperLib.Set.biconvexSliceRight`. -/
@[grind =] lemma mem_biconvexSliceRight_iff {B : Set (E × F)} {Y : Set F} {x : E}
    {y : F} : y ∈ biconvexSliceRight B Y x ↔ y ∈ Y ∧ (x, y) ∈ B := .rfl

@[simp] lemma biconvexSliceLeft_iInter {ι : Type*} [Nonempty ι] (B : ι → Set (E × F))
    (X : Set E) (y : F) :
    biconvexSliceLeft (⋂ i, B i) X y = ⋂ i, biconvexSliceLeft (B i) X y := by
  ext x; simp [mem_biconvexSliceLeft_iff, forall_and]

@[simp] lemma biconvexSliceRight_iInter {ι : Type*} [Nonempty ι] (B : ι → Set (E × F))
    (Y : Set F) (x : E) :
    biconvexSliceRight (⋂ i, B i) Y x = ⋂ i, biconvexSliceRight (B i) Y x := by
  ext y; simp [mem_biconvexSliceRight_iff, forall_and]

end Slices

section BiconvexDefs
variable {E F : Type*} [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]

/-- A set `B ⊆ E × F` is *biconvex on `(X, Y)`* if `B ⊆ X ×ˢ Y`, every left slice
`biconvexSliceLeft B X y` (`y ∈ Y`) is convex, and every right slice `biconvexSliceRight B Y x`
(`x ∈ X`) is convex. -/
@[expose] def IsBiconvexOn (B : Set (E × F)) (X : Set E) (Y : Set F) : Prop :=
  B ⊆ X ×ˢ Y ∧ (∀ y ∈ Y, Convex ℝ (biconvexSliceLeft B X y)) ∧
    (∀ x ∈ X, Convex ℝ (biconvexSliceRight B Y x))

/-- Definitional equality for `PaperLib.Set.IsBiconvexOn`. -/
lemma isBiconvexOn_def (B : Set (E × F)) (X : Set E) (Y : Set F) :
    IsBiconvexOn B X Y = (B ⊆ X ×ˢ Y ∧ (∀ y ∈ Y, Convex ℝ (biconvexSliceLeft B X y)) ∧
      (∀ x ∈ X, Convex ℝ (biconvexSliceRight B Y x))) := rfl

/-- Unfolding characterization of `PaperLib.Set.IsBiconvexOn`. -/
@[grind =] lemma isBiconvexOn_iff {B : Set (E × F)} {X : Set E} {Y : Set F} :
    IsBiconvexOn B X Y ↔ B ⊆ X ×ˢ Y ∧ (∀ y ∈ Y, Convex ℝ (biconvexSliceLeft B X y)) ∧
      (∀ x ∈ X, Convex ℝ (biconvexSliceRight B Y x)) := .rfl

/-- Unpacks the ambient containment `B ⊆ X ×ˢ Y` from `IsBiconvexOn B X Y`. -/
theorem IsBiconvexOn.subset_prod {B : Set (E × F)} {X : Set E} {Y : Set F}
    (hB : IsBiconvexOn B X Y) : B ⊆ X ×ˢ Y := hB.1

/-- Every left slice at `y ∈ Y` of a biconvex set on `(X, Y)` is convex. -/
theorem IsBiconvexOn.convex_biconvexSliceLeft {B : Set (E × F)} {X : Set E} {Y : Set F}
    (hB : IsBiconvexOn B X Y) {y : F} (hy : y ∈ Y) : Convex ℝ (biconvexSliceLeft B X y) :=
  hB.2.1 y hy

/-- Every right slice at `x ∈ X` of a biconvex set on `(X, Y)` is convex. -/
theorem IsBiconvexOn.convex_biconvexSliceRight {B : Set (E × F)} {X : Set E} {Y : Set F}
    (hB : IsBiconvexOn B X Y) {x : E} (hx : x ∈ X) : Convex ℝ (biconvexSliceRight B Y x) :=
  hB.2.2 x hx

/-- A subset `B ⊆ E × F` is *biconvex* if every vertical and horizontal slice in `E × F` is
convex. -/
@[expose] def IsBiconvex (B : Set (E × F)) : Prop :=
  (∀ y : F, Convex ℝ {x : E | (x, y) ∈ B}) ∧ (∀ x : E, Convex ℝ {y : F | (x, y) ∈ B})

/-- Definitional equality for `PaperLib.Set.IsBiconvex`. -/
lemma isBiconvex_def (B : Set (E × F)) :
    IsBiconvex B = ((∀ y : F, Convex ℝ {x : E | (x, y) ∈ B}) ∧
      (∀ x : E, Convex ℝ {y : F | (x, y) ∈ B})) := rfl

/-- Unfolding characterization of `PaperLib.Set.IsBiconvex`. -/
@[grind =] lemma isBiconvex_iff {B : Set (E × F)} :
    IsBiconvex B ↔ (∀ y : F, Convex ℝ {x : E | (x, y) ∈ B}) ∧
      (∀ x : E, Convex ℝ {y : F | (x, y) ∈ B}) := .rfl

/-- Biconvexity on `(univ, univ)` agrees with global `PaperLib.Set.IsBiconvex`. -/
theorem isBiconvexOn_univ_iff {B : Set (E × F)} :
    IsBiconvexOn B (_root_.Set.univ : Set E) (_root_.Set.univ : Set F) ↔ IsBiconvex B := by
  simp [isBiconvexOn_iff, isBiconvex_iff, biconvexSliceLeft, biconvexSliceRight]

/-- Any set biconvex on `(X, Y)` is globally biconvex in `E × F`. -/
theorem IsBiconvexOn.isBiconvex {B : Set (E × F)} {X : Set E} {Y : Set F}
    (hB : IsBiconvexOn B X Y) : IsBiconvex B := by
  refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · by_cases hy : y ∈ Y
    · have hsub : {x : E | (x, y) ∈ B} = biconvexSliceLeft B X y := by
        ext x; exact ⟨fun hx ↦ ⟨(hB.subset_prod hx).1, hx⟩, fun hx ↦ hx.2⟩
      rw [hsub]
      exact hB.convex_biconvexSliceLeft hy
    · have hemp : {x : E | (x, y) ∈ B} = ∅ := by
        ext x; exact ⟨fun hx ↦ absurd (hB.subset_prod hx).2 hy, False.elim⟩
      rw [hemp]
      exact convex_empty
  · by_cases hx : x ∈ X
    · have hsub : {y : F | (x, y) ∈ B} = biconvexSliceRight B Y x := by
        ext y; exact ⟨fun hy ↦ ⟨(hB.subset_prod hy).2, hy⟩, fun hy ↦ hy.2⟩
      rw [hsub]
      exact hB.convex_biconvexSliceRight hx
    · have hemp : {y : F | (x, y) ∈ B} = ∅ := by
        ext y; exact ⟨fun hy ↦ absurd (hB.subset_prod hy).1 hx, False.elim⟩
      rw [hemp]
      exact convex_empty

/-- Relative biconvexity on `(X, Y)` equals containment in `X ×ˢ Y` together with global
biconvexity. -/
theorem isBiconvexOn_iff_subset_and_isBiconvex {B : Set (E × F)} {X : Set E} {Y : Set F} :
    IsBiconvexOn B X Y ↔ B ⊆ X ×ˢ Y ∧ IsBiconvex B := by
  refine ⟨fun h ↦ ⟨h.subset_prod, h.isBiconvex⟩, fun ⟨hsub, hbi⟩ ↦ ⟨hsub, fun y _ ↦ ?_, ?_⟩⟩
  · have heq : biconvexSliceLeft B X y = {x : E | (x, y) ∈ B} := by
      ext x; exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨(hsub hx).1, hx⟩⟩
    rw [heq]; exact hbi.1 y
  · intro x _
    have heq : biconvexSliceRight B Y x = {y : F | (x, y) ∈ B} := by
      ext y; exact ⟨fun hy ↦ hy.2, fun hy ↦ ⟨(hsub hy).2, hy⟩⟩
    rw [heq]; exact hbi.2 x

end BiconvexDefs

/-! ### Convexity and intersection closure -/

section Closure
variable {E F : Type*}

/-- Every convex subset of `E × F` is biconvex. -/
theorem Convex.isBiconvex [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    {B : Set (E × F)} (hB : Convex ℝ B) : IsBiconvex B := by
  refine ⟨fun y x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_, fun x y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  · have hmem := hB hx₁ hx₂ ha hb hab
    simpa [hab, ← add_smul] using hmem
  · have hmem := hB hy₁ hy₂ ha hb hab
    simpa [hab, ← add_smul] using hmem

/-- Every convex subset of `X ×ˢ Y` is biconvex on `(X, Y)`. -/
theorem Convex.isBiconvexOn_of_subset [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F]
    [Module ℝ F] {B : Set (E × F)} {X : Set E} {Y : Set F} (hsub : B ⊆ X ×ˢ Y)
    (hB : Convex ℝ B) : IsBiconvexOn B X Y :=
  isBiconvexOn_iff_subset_and_isBiconvex.mpr ⟨hsub, Convex.isBiconvex hB⟩

/-- The Cartesian product of two convex sets `X` and `Y` is biconvex on `(X, Y)`. -/
theorem Convex.prod_isBiconvexOn [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]
    {X : Set E} {Y : Set F} (hX : Convex ℝ X) (hY : Convex ℝ Y) :
    IsBiconvexOn (X ×ˢ Y) X Y := by
  refine ⟨_root_.Set.Subset.rfl, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · have heq : biconvexSliceLeft (X ×ˢ Y) X y = X := by
      ext x; simp [mem_biconvexSliceLeft_iff, hy]
    rwa [heq]
  · have heq : biconvexSliceRight (X ×ˢ Y) Y x = Y := by
      ext y; simp [mem_biconvexSliceRight_iff, hx]
    rwa [heq]

variable [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]

/-- The intersection of two biconvex sets on `(X, Y)` is biconvex on `(X, Y)`. -/
theorem IsBiconvexOn.inter {B₁ B₂ : Set (E × F)} {X : Set E} {Y : Set F}
    (h₁ : IsBiconvexOn B₁ X Y) (h₂ : IsBiconvexOn B₂ X Y) : IsBiconvexOn (B₁ ∩ B₂) X Y := by
  refine ⟨_root_.Set.inter_subset_left.trans h₁.subset_prod, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · have heq : biconvexSliceLeft (B₁ ∩ B₂) X y =
        biconvexSliceLeft B₁ X y ∩ biconvexSliceLeft B₂ X y := by
      ext x; simp only [_root_.Set.mem_inter_iff, mem_biconvexSliceLeft_iff]; tauto
    rw [heq]
    exact (h₁.convex_biconvexSliceLeft hy).inter (h₂.convex_biconvexSliceLeft hy)
  · have heq : biconvexSliceRight (B₁ ∩ B₂) Y x =
        biconvexSliceRight B₁ Y x ∩ biconvexSliceRight B₂ Y x := by
      ext y; simp only [_root_.Set.mem_inter_iff, mem_biconvexSliceRight_iff]; tauto
    rw [heq]
    exact (h₁.convex_biconvexSliceRight hx).inter (h₂.convex_biconvexSliceRight hx)

/-- The intersection of a nonempty indexed family of biconvex sets on `(X, Y)` is biconvex on
`(X, Y)`. -/
theorem IsBiconvexOn.iInter {ι : Type*} [Nonempty ι] {B : ι → Set (E × F)} {X : Set E}
    {Y : Set F} (hB : ∀ i, IsBiconvexOn (B i) X Y) : IsBiconvexOn (⋂ i, B i) X Y := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨(_root_.Set.iInter_subset B i₀).trans (hB i₀).subset_prod, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · rw [biconvexSliceLeft_iInter]
    exact convex_iInter fun i ↦ (hB i).convex_biconvexSliceLeft hy
  · rw [biconvexSliceRight_iInter]
    exact convex_iInter fun i ↦ (hB i).convex_biconvexSliceRight hx

/-- The intersection of a nonempty collection of biconvex sets on `(X, Y)` is biconvex on
`(X, Y)`. -/
theorem IsBiconvexOn.sInter {S : Set (Set (E × F))} {X : Set E} {Y : Set F} (hSne : S.Nonempty)
    (hS : ∀ B ∈ S, IsBiconvexOn B X Y) : IsBiconvexOn (⋂₀ S) X Y := by
  let _ : Nonempty S := hSne.to_subtype
  rw [_root_.Set.sInter_eq_iInter]
  exact IsBiconvexOn.iInter fun B : S ↦ hS B.1 B.2

/-- The bounded intersection over a nonempty index set `s` of biconvex sets on `(X, Y)` is
biconvex on `(X, Y)`. -/
theorem IsBiconvexOn.biInter {ι : Type*} {s : Set ι} (hs : s.Nonempty) {B : ι → Set (E × F)}
    {X : Set E} {Y : Set F} (hB : ∀ i ∈ s, IsBiconvexOn (B i) X Y) :
    IsBiconvexOn (⋂ i ∈ s, B i) X Y := by
  let _ : Nonempty s := hs.to_subtype
  rw [_root_.Set.biInter_eq_iInter]
  exact IsBiconvexOn.iInter fun i : s ↦ hB i.1 i.2

/-- Intersecting `(X ×ˢ Y)` with an arbitrary (possibly empty) family of biconvex sets on
`(X, Y)` is biconvex on `(X, Y)` whenever `X` and `Y` are convex. -/
theorem isBiconvexOn_prod_inter_iInter {ι : Type*} {X : Set E} {Y : Set F}
    (hX : Convex ℝ X) (hY : Convex ℝ Y) {B : ι → Set (E × F)}
    (hB : ∀ i, IsBiconvexOn (B i) X Y) : IsBiconvexOn ((X ×ˢ Y) ∩ ⋂ i, B i) X Y := by
  refine ⟨_root_.Set.inter_subset_left, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · have heq : biconvexSliceLeft ((X ×ˢ Y) ∩ ⋂ i, B i) X y =
        X ∩ ⋂ i, biconvexSliceLeft (B i) X y := by
      ext x
      simp only [mem_biconvexSliceLeft_iff, _root_.Set.mem_inter_iff, _root_.Set.mem_prod,
        _root_.Set.mem_iInter]
      exact ⟨fun ⟨hx, _, hi⟩ ↦ ⟨hx, fun i ↦ ⟨hx, hi i⟩⟩,
        fun ⟨hx, hi⟩ ↦ ⟨hx, ⟨hx, hy⟩, fun i ↦ (hi i).2⟩⟩
    rw [heq]
    exact hX.inter (convex_iInter fun i ↦ (hB i).convex_biconvexSliceLeft hy)
  · have heq : biconvexSliceRight ((X ×ˢ Y) ∩ ⋂ i, B i) Y x =
        Y ∩ ⋂ i, biconvexSliceRight (B i) Y x := by
      ext y
      simp only [mem_biconvexSliceRight_iff, _root_.Set.mem_inter_iff, _root_.Set.mem_prod,
        _root_.Set.mem_iInter]
      exact ⟨fun ⟨hy, _, hi⟩ ↦ ⟨hy, fun i ↦ ⟨hy, hi i⟩⟩,
        fun ⟨hy, hi⟩ ↦ ⟨hy, ⟨hx, hy⟩, fun i ↦ (hi i).2⟩⟩
    rw [heq]
    exact hY.inter (convex_iInter fun i ↦ (hB i).convex_biconvexSliceRight hx)

/-- The intersection of two globally biconvex sets in `E × F` is biconvex. -/
theorem IsBiconvex.inter {B₁ B₂ : Set (E × F)} (h₁ : IsBiconvex B₁) (h₂ : IsBiconvex B₂) :
    IsBiconvex (B₁ ∩ B₂) := by
  rw [← isBiconvexOn_univ_iff] at h₁ h₂ ⊢
  exact h₁.inter h₂

/-- The intersection of an arbitrary indexed family of globally biconvex sets in `E × F` is
biconvex (including empty index types). -/
theorem IsBiconvex.iInter {ι : Type*} {B : ι → Set (E × F)} (hB : ∀ i, IsBiconvex (B i)) :
    IsBiconvex (⋂ i, B i) := by
  refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · have heq : {x : E | (x, y) ∈ ⋂ i, B i} = ⋂ i, {x : E | (x, y) ∈ B i} := by
      ext x; simp
    rw [heq]
    exact convex_iInter fun i ↦ (hB i).1 y
  · have heq : {y : F | (x, y) ∈ ⋂ i, B i} = ⋂ i, {y : F | (x, y) ∈ B i} := by
      ext y; simp
    rw [heq]
    exact convex_iInter fun i ↦ (hB i).2 x

/-- The intersection of an arbitrary collection of globally biconvex sets in `E × F` is
biconvex. -/
theorem IsBiconvex.sInter {S : Set (Set (E × F))} (hS : ∀ B ∈ S, IsBiconvex B) :
    IsBiconvex (⋂₀ S) := by
  rw [_root_.Set.sInter_eq_iInter]
  exact IsBiconvex.iInter fun B : S ↦ hS B.1 B.2

/-- The bounded intersection of an arbitrary collection of globally biconvex sets is biconvex. -/
theorem IsBiconvex.biInter {ι : Type*} {s : Set ι} {B : ι → Set (E × F)}
    (hB : ∀ i ∈ s, IsBiconvex (B i)) : IsBiconvex (⋂ i ∈ s, B i) := by
  rw [_root_.Set.biInter_eq_iInter]
  exact IsBiconvex.iInter fun i : s ↦ hB i.1 i.2

end Closure

/-! ### Nontrivial geometric and empty-intersection witnesses -/

section Witnesses

/-- Open first-and-third quadrants union `{(x, y) | (x < 0 ∧ y < 0) ∨ (0 < x ∧ 0 < y)}` in `ℝ × ℝ`,
which is biconvex yet neither convex nor connected. -/
@[expose] def biconvexQuadrants : Set (ℝ × ℝ) :=
  {p | (p.1 < 0 ∧ p.2 < 0) ∨ (0 < p.1 ∧ 0 < p.2)}

/-- Definitional equality for `PaperLib.Set.biconvexQuadrants`. -/
lemma biconvexQuadrants_def :
    biconvexQuadrants = {p : ℝ × ℝ | (p.1 < 0 ∧ p.2 < 0) ∨ (0 < p.1 ∧ 0 < p.2)} := rfl

/-- Membership characterization for `PaperLib.Set.biconvexQuadrants`. -/
@[grind =] lemma mem_biconvexQuadrants_iff {p : ℝ × ℝ} :
    p ∈ biconvexQuadrants ↔ (p.1 < 0 ∧ p.2 < 0) ∨ (0 < p.1 ∧ 0 < p.2) := .rfl

/-- `PaperLib.Set.biconvexQuadrants` is biconvex in `ℝ × ℝ`. -/
theorem isBiconvex_biconvexQuadrants : IsBiconvex biconvexQuadrants := by
  refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · have hslice : {x : ℝ | (x, y) ∈ biconvexQuadrants} = _root_.Set.Iio 0 := by
        ext x
        simp only [mem_biconvexQuadrants_iff, _root_.Set.mem_ofPred_eq, _root_.Set.mem_Iio]
        exact ⟨fun h ↦ by rcases h with ⟨hx, _⟩ | ⟨_, hy'⟩ <;> linarith, fun h ↦ Or.inl ⟨h, hy⟩⟩
      rw [hslice]; exact convex_Iio 0
    · have hslice : {x : ℝ | (x, (0 : ℝ)) ∈ biconvexQuadrants} = ∅ := by
        ext x; simp [mem_biconvexQuadrants_iff]
      rw [hslice]; exact convex_empty
    · have hslice : {x : ℝ | (x, y) ∈ biconvexQuadrants} = _root_.Set.Ioi 0 := by
        ext x
        simp only [mem_biconvexQuadrants_iff, _root_.Set.mem_ofPred_eq, _root_.Set.mem_Ioi]
        exact ⟨fun h ↦ by rcases h with ⟨_, hy'⟩ | ⟨hx, _⟩ <;> linarith, fun h ↦ Or.inr ⟨h, hy⟩⟩
      rw [hslice]; exact convex_Ioi 0
  · rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hslice : {y : ℝ | (x, y) ∈ biconvexQuadrants} = _root_.Set.Iio 0 := by
        ext y
        simp only [mem_biconvexQuadrants_iff, _root_.Set.mem_ofPred_eq, _root_.Set.mem_Iio]
        exact ⟨fun h ↦ by rcases h with ⟨_, hy⟩ | ⟨hx', _⟩ <;> linarith, fun h ↦ Or.inl ⟨hx, h⟩⟩
      rw [hslice]; exact convex_Iio 0
    · have hslice : {y : ℝ | ((0 : ℝ), y) ∈ biconvexQuadrants} = ∅ := by
        ext y; simp [mem_biconvexQuadrants_iff]
      rw [hslice]; exact convex_empty
    · have hslice : {y : ℝ | (x, y) ∈ biconvexQuadrants} = _root_.Set.Ioi 0 := by
        ext y
        simp only [mem_biconvexQuadrants_iff, _root_.Set.mem_ofPred_eq, _root_.Set.mem_Ioi]
        exact ⟨fun h ↦ by rcases h with ⟨hx', _⟩ | ⟨_, hy⟩ <;> linarith, fun h ↦ Or.inr ⟨hx, h⟩⟩
      rw [hslice]; exact convex_Ioi 0

/-- `PaperLib.Set.biconvexQuadrants` is not convex in `ℝ × ℝ`, since `(0, 0)` lies halfway
between `(-1, -1)` and `(1, 1)`. -/
theorem not_convex_biconvexQuadrants : ¬ Convex ℝ biconvexQuadrants := by
  intro hconv
  have hm := hconv (Or.inl ⟨by norm_num, by norm_num⟩ : (-1, -1) ∈ biconvexQuadrants)
    (Or.inr ⟨by norm_num, by norm_num⟩ : (1, 1) ∈ biconvexQuadrants)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • ((-1 : ℝ), (-1 : ℝ)) + (1 / 2 : ℝ) • ((1 : ℝ), (1 : ℝ)) = (0, 0) := by
    ext <;> norm_num
  rw [hmid, mem_biconvexQuadrants_iff] at hm
  norm_num at hm

/-- `PaperLib.Set.biconvexQuadrants` is disconnected (not preconnected) in `ℝ × ℝ`. -/
theorem not_isPreconnected_biconvexQuadrants : ¬ IsPreconnected biconvexQuadrants := by
  intro hpre
  let U : Set (ℝ × ℝ) := {p | p.1 < 0}
  let V : Set (ℝ × ℝ) := {p | 0 < p.1}
  have hU : IsOpen U := isOpen_Iio.preimage continuous_fst
  have hV : IsOpen V := isOpen_Ioi.preimage continuous_fst
  have hcov : biconvexQuadrants ⊆ U ∪ V := fun p hp ↦ by
    rcases hp with ⟨hx, _⟩ | ⟨hx, _⟩
    · exact Or.inl hx
    · exact Or.inr hx
  have hnon := hpre U V hU hV hcov
    ⟨(-1, -1), Or.inl ⟨by norm_num, by norm_num⟩, by norm_num [U]⟩
    ⟨(1, 1), Or.inr ⟨by norm_num, by norm_num⟩, by norm_num [V]⟩
  rcases hnon with ⟨p, _, hpU, hpV⟩
  exact absurd
    (lt_trans (_root_.Set.mem_ofPred_eq.mp hpV) (_root_.Set.mem_ofPred_eq.mp hpU)) (lt_irrefl 0)

/-- `PaperLib.Set.biconvexQuadrants` is not connected in `ℝ × ℝ`. -/
theorem not_isConnected_biconvexQuadrants : ¬ IsConnected biconvexQuadrants :=
  fun h ↦ not_isPreconnected_biconvexQuadrants h.isPreconnected

/-- Sharpness witness for `PaperLib.Set.IsBiconvexOn.sInter`: when `X ×ˢ Y ≠ Set.univ`, the
empty intersection `⋂₀ ∅ = Set.univ` fails `IsBiconvexOn X Y` because `Set.univ ⊈ X ×ˢ Y`. -/
theorem not_isBiconvexOn_sInter_empty :
    ¬ IsBiconvexOn (⋂₀ (∅ : Set (Set (ℝ × ℝ)))) (_root_.Set.Icc (0 : ℝ) 1)
      (_root_.Set.Icc (0 : ℝ) 1) := by
  intro h
  have hmem : ((2 : ℝ), (2 : ℝ)) ∈ _root_.Set.Icc (0 : ℝ) 1 ×ˢ _root_.Set.Icc (0 : ℝ) 1 :=
    h.subset_prod (by simp)
  norm_num at hmem

end Witnesses

end PaperLib.Set
