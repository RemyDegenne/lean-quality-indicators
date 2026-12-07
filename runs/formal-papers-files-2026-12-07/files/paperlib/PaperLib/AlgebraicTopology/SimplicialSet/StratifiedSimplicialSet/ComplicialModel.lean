module

public import PaperLib.AlgebraicTopology.SimplicialSet.StratifiedSimplicialSet.Defs
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# Complicial Simplices, Horns, and Elementary Anodyne Extensions

This module defines standard complicial simplices and horns, elementary complicial anodyne
extensions, complicial fibrations, unique lifting, and the predicates defining weak and strict
complicial sets:
- The `i`-admissible neighborhood `InHornNeighborhood`, standard `i`-admissible simplices
  `complicialSimplex` (`Δ^i[n]`), thinness domains and codomains `complicialThinnessDomain`
  (`Δ^i[n]'`) and `complicialThinnessCodomain` (`Δ^i[n]''`), and complicial horns `complicialHorn`
  (`Λ^i[n]`), together with face-marking characterizations;
- Regular complicial horn inclusions `complicialHornInclusion` and entire thinness extensions
  `complicialThinnessExtension`, including the `n ≤ 1` identity bridge to `n ≥ 1` indexing
  (`arrow_mk_complicialThinnessExtension_eq_id`,
  `hasLiftingProperty_complicialThinnessExtension_succ_iff`,
  `hasUniqueLiftingProperty_complicialThinnessExtension_succ_iff`);
- Elementary complicial anodyne extensions `IsElementaryAnodyne` / `elementaryAnodynes`, their
  weakly saturated closure `anodyneExtensions`, complicial fibrations `complicialFibrations`,
  unique lifting `HasUniqueLiftingProperty`, and the predicates `IsComplicial` and
  `IsStrictComplicial`.

## Main declarations

- `PaperLib.StratSSet.InHornNeighborhood`, `PaperLib.StratSSet.complicialSimplex`,
  `PaperLib.StratSSet.complicialThinnessDomain`, `PaperLib.StratSSet.complicialThinnessCodomain`,
  `PaperLib.StratSSet.complicialHorn`: standard complicial simplices and horns in `StratSSet`.
- `PaperLib.StratSSet.complicialHornInclusion`, `PaperLib.StratSSet.complicialThinnessExtension`:
  elementary horn and thinness extensions and their low-dimensional identity bridge.
- `PaperLib.StratSSet.IsElementaryAnodyne`, `PaperLib.StratSSet.elementaryAnodynes`,
  `PaperLib.StratSSet.anodyneExtensions`, `PaperLib.StratSSet.complicialFibrations`,
  `PaperLib.StratSSet.IsComplicial`, `PaperLib.StratSSet.HasUniqueLiftingProperty`,
  `PaperLib.StratSSet.IsStrictComplicial`: complicial anodyne extensions, complicial fibrations,
  unique lifting, and weak and strict complicial set predicates.

## References

* [D. R. B. Verity, *Weak complicial sets I. Basic homotopy theory*][verity_2008_weak] (2008),
  Adv. Math. 219(4), 1081--1149, doi:10.1016/j.aim.2008.06.003.
* [V. Ozornova and M. Rovelli, *Model structures for (∞,n)–categories on (pre)stratified
  simplicial sets and prestratified simplicial spaces*][ozornova_rovelli_2020] (2020),
  Algebr. Geom. Topol. 20(3), 1543--1600, doi:10.2140/agt.2020.20.1543, arXiv:1809.10621.
-/

public section

universe u

open CategoryTheory Opposite
open scoped Simplicial

namespace PaperLib.StratSSet

section SimplexStratifications

/-- Membership of `i' : Fin (n + 1)` in the `i`-admissible neighborhood `{i - 1, i, i + 1} ∩ [n]`
around `i : Fin (n + 1)`, expressed in `ℕ` without clamping subtraction as
`i.val ≤ i'.val + 1 ∧ i'.val ≤ i.val + 1`. -/
@[expose]
def InHornNeighborhood {n : ℕ} (i i' : Fin (n + 1)) : Prop :=
  i.val ≤ i'.val + 1 ∧ i'.val ≤ i.val + 1

/-- `i'` lies in the admissible neighborhood of `i` iff `|i' - i| ≤ 1` in `ℕ`. -/
@[grind =]
lemma inHornNeighborhood_iff {n : ℕ} (i i' : Fin (n + 1)) :
    InHornNeighborhood i i' ↔ i.val ≤ i'.val + 1 ∧ i'.val ≤ i.val + 1 :=
  Iff.rfl

/-- Every vertex `i : Fin (n + 1)` belongs to its own `i`-admissible neighborhood. -/
lemma inHornNeighborhood_self {n : ℕ} (i : Fin (n + 1)) : InHornNeighborhood i i :=
  ⟨Nat.le_succ i.val, Nat.le_succ i.val⟩

/-- Symmetry of adjacency `|i' - i| ≤ 1` in `Fin (n + 1)`. -/
lemma InHornNeighborhood.symm {n : ℕ} {i i' : Fin (n + 1)} (h : InHornNeighborhood i i') :
    InHornNeighborhood i' i :=
  ⟨h.2, h.1⟩

/-- In `Fin 3`, vertices `0` and `2` do not lie in each other's admissible neighborhood. -/
lemma not_inHornNeighborhood_zero_two : ¬ InHornNeighborhood (0 : Fin 3) (2 : Fin 3) := by
  rw [inHornNeighborhood_iff]
  decide

/-- The stratification on `Δ[n]` for the `i`-admissible `n`-simplex `Δ^i[n]`: a
positive-dimensional simplex `α : Δ[n] _⦋m⦌` is marked iff it is degenerate or its vertex range
contains the neighborhood `{i' : Fin (n + 1) | InHornNeighborhood i i'}` around `i`. -/
@[expose]
def complicialSimplexStratification (n : ℕ) (i : Fin (n + 1)) :
    SSet.Stratification (Δ[n] : SSet.{u}) :=
  SSet.Stratification.ofSets fun m ↦
    {α : Δ[n] _⦋m⦌ | ∀ i' : Fin (n + 1), InHornNeighborhood i i' → i' ∈ Set.range α}

/-- Definitional unfolding of `complicialSimplexStratification n i`. -/
lemma complicialSimplexStratification_def (n : ℕ) (i : Fin (n + 1)) :
    complicialSimplexStratification.{u} n i =
      SSet.Stratification.ofSets fun m ↦
        {α : Δ[n] _⦋m⦌ | ∀ i' : Fin (n + 1), InHornNeighborhood i i' → i' ∈ Set.range α} :=
  rfl

/-- Membership characterization for `complicialSimplexStratification n i`. -/
@[grind =]
lemma mem_complicialSimplexStratification_iff {n m : ℕ} (i : Fin (n + 1)) (α : Δ[n] _⦋m⦌) :
    (complicialSimplexStratification.{u} n i).Mem α ↔
      1 ≤ m ∧ (α ∈ Δ[n].degenerate m ∨
        ∀ i' : Fin (n + 1), InHornNeighborhood i i' → i' ∈ Set.range α) := by
  rw [complicialSimplexStratification_def, SSet.Stratification.mem_ofSets_iff]
  rfl

/-- Stratification on `Δ[n]` for the domain `Δ^i[n]'` of the `i`-th complicial thinness extension,
obtained from `complicialSimplexStratification n i` by additionally marking all positive-dimensional
`(n - 1)`-simplices containing vertex `i` (expressed via `m + 1 = n`). -/
@[expose]
def complicialThinnessDomainStratification (n : ℕ) (i : Fin (n + 1)) :
    SSet.Stratification (Δ[n] : SSet.{u}) :=
  SSet.Stratification.ofSets fun m ↦
    {α : Δ[n] _⦋m⦌ |
      (∀ i' : Fin (n + 1), InHornNeighborhood i i' → i' ∈ Set.range α) ∨
        (m + 1 = n ∧ i ∈ Set.range α)}

/-- Definitional unfolding of `complicialThinnessDomainStratification n i`. -/
lemma complicialThinnessDomainStratification_def (n : ℕ) (i : Fin (n + 1)) :
    complicialThinnessDomainStratification.{u} n i =
      SSet.Stratification.ofSets fun m ↦
        {α : Δ[n] _⦋m⦌ |
          (∀ i' : Fin (n + 1), InHornNeighborhood i i' → i' ∈ Set.range α) ∨
            (m + 1 = n ∧ i ∈ Set.range α)} :=
  rfl

/-- Membership characterization for `complicialThinnessDomainStratification n i`. -/
@[grind =]
lemma mem_complicialThinnessDomainStratification_iff {n m : ℕ} (i : Fin (n + 1))
    (α : Δ[n] _⦋m⦌) :
    (complicialThinnessDomainStratification.{u} n i).Mem α ↔
      1 ≤ m ∧ (α ∈ Δ[n].degenerate m ∨
        (∀ i' : Fin (n + 1), InHornNeighborhood i i' → i' ∈ Set.range α) ∨
          (m + 1 = n ∧ i ∈ Set.range α)) := by
  rw [complicialThinnessDomainStratification_def, SSet.Stratification.mem_ofSets_iff]
  rfl

/-- Stratification on `Δ[n]` for the codomain `Δ^i[n]''` of the `i`-th complicial thinness
extension, obtained from `complicialThinnessDomainStratification n i` by marking all
positive-dimensional `(n - 1)`-simplices (expressed via `m + 1 = n`). -/
@[expose]
def complicialThinnessCodomainStratification (n : ℕ) (i : Fin (n + 1)) :
    SSet.Stratification (Δ[n] : SSet.{u}) :=
  SSet.Stratification.ofSets fun m ↦
    {α : Δ[n] _⦋m⦌ |
      (∀ i' : Fin (n + 1), InHornNeighborhood i i' → i' ∈ Set.range α) ∨ m + 1 = n}

/-- Definitional unfolding of `complicialThinnessCodomainStratification n i`. -/
lemma complicialThinnessCodomainStratification_def (n : ℕ) (i : Fin (n + 1)) :
    complicialThinnessCodomainStratification.{u} n i =
      SSet.Stratification.ofSets fun m ↦
        {α : Δ[n] _⦋m⦌ |
          (∀ i' : Fin (n + 1), InHornNeighborhood i i' → i' ∈ Set.range α) ∨ m + 1 = n} :=
  rfl

/-- Membership characterization for `complicialThinnessCodomainStratification n i`. -/
@[grind =]
lemma mem_complicialThinnessCodomainStratification_iff {n m : ℕ} (i : Fin (n + 1))
    (α : Δ[n] _⦋m⦌) :
    (complicialThinnessCodomainStratification.{u} n i).Mem α ↔
      1 ≤ m ∧ (α ∈ Δ[n].degenerate m ∨
        (∀ i' : Fin (n + 1), InHornNeighborhood i i' → i' ∈ Set.range α) ∨ m + 1 = n) := by
  rw [complicialThinnessCodomainStratification_def, SSet.Stratification.mem_ofSets_iff]
  rfl

/-- The `i`-admissible standard `n`-simplex `Δ^i[n]` in `StratSSet`, in which a positive-dimensional
non-degenerate simplex is marked iff its vertex set contains `{i - 1, i, i + 1} ∩ [n]`. -/
@[expose, simps]
def complicialSimplex (n : ℕ) (i : Fin (n + 1)) : StratSSet.{u} where
  obj := Δ[n]
  strat := complicialSimplexStratification n i

/-- Definitional unfolding of `complicialSimplex n i`. -/
lemma complicialSimplex_def (n : ℕ) (i : Fin (n + 1)) :
    complicialSimplex.{u} n i = ⟨Δ[n], complicialSimplexStratification n i⟩ :=
  rfl

/-- Domain `Δ^i[n]'` of the `i`-th complicial thinness extension, obtained from `Δ^i[n]` by also
marking every positive-dimensional `(n - 1)`-simplex containing vertex `i`. -/
@[expose, simps]
def complicialThinnessDomain (n : ℕ) (i : Fin (n + 1)) : StratSSet.{u} where
  obj := Δ[n]
  strat := complicialThinnessDomainStratification n i

/-- Definitional unfolding of `complicialThinnessDomain n i`. -/
lemma complicialThinnessDomain_def (n : ℕ) (i : Fin (n + 1)) :
    complicialThinnessDomain.{u} n i = ⟨Δ[n], complicialThinnessDomainStratification n i⟩ :=
  rfl

/-- Codomain `Δ^i[n]''` of the `i`-th complicial thinness extension, obtained from `Δ^i[n]'` by
marking all positive-dimensional `(n - 1)`-simplices. -/
@[expose, simps]
def complicialThinnessCodomain (n : ℕ) (i : Fin (n + 1)) : StratSSet.{u} where
  obj := Δ[n]
  strat := complicialThinnessCodomainStratification n i

/-- Definitional unfolding of `complicialThinnessCodomain n i`. -/
lemma complicialThinnessCodomain_def (n : ℕ) (i : Fin (n + 1)) :
    complicialThinnessCodomain.{u} n i = ⟨Δ[n], complicialThinnessCodomainStratification n i⟩ :=
  rfl

/-- Every simplex marked in `Δ^i[n]` is marked in `Δ^i[n]'`. -/
lemma le_complicialThinnessDomain_strat (n : ℕ) (i : Fin (n + 1)) :
    (complicialSimplex.{u} n i).strat ≤ (complicialThinnessDomain.{u} n i).strat := by
  change complicialSimplexStratification.{u} n i ≤ complicialThinnessDomainStratification.{u} n i
  rw [SSet.Stratification.le_iff]
  intro m α hα
  rw [mem_complicialSimplexStratification_iff] at hα
  rw [mem_complicialThinnessDomainStratification_iff]
  rcases hα with ⟨hm, hdeg | hrange⟩
  · exact ⟨hm, Or.inl hdeg⟩
  · exact ⟨hm, Or.inr (Or.inl hrange)⟩

/-- Every simplex marked in `Δ^i[n]'` is marked in `Δ^i[n]''`. -/
lemma le_complicialThinnessCodomain_strat (n : ℕ) (i : Fin (n + 1)) :
    (complicialThinnessDomain.{u} n i).strat ≤ (complicialThinnessCodomain.{u} n i).strat := by
  change complicialThinnessDomainStratification.{u} n i ≤
    complicialThinnessCodomainStratification.{u} n i
  rw [SSet.Stratification.le_iff]
  intro m α hα
  rw [mem_complicialThinnessDomainStratification_iff] at hα
  rw [mem_complicialThinnessCodomainStratification_iff]
  rcases hα with ⟨hm, hdeg | hrange | ⟨hm1, _⟩⟩
  · exact ⟨hm, Or.inl hdeg⟩
  · exact ⟨hm, Or.inr (Or.inl hrange)⟩
  · exact ⟨hm, Or.inr (Or.inr hm1)⟩

end SimplexStratifications

section HornsAndThinnessExtensions

/-- The `i`-th complicial `n`-horn `Λ^i[n]` in `StratSSet`, obtained by restricting the marking of
`Δ^i[n]` along the horn inclusion `Λ[n, i].ι : Λ[n, i] ⟶ Δ[n]`. -/
@[expose, simps]
def complicialHorn (n : ℕ) (i : Fin (n + 1)) : StratSSet.{u} where
  obj := Λ[n, i]
  strat := (complicialSimplexStratification n i).comap Λ[n, i].ι

/-- Definitional unfolding of `complicialHorn n i`. -/
lemma complicialHorn_def (n : ℕ) (i : Fin (n + 1)) :
    complicialHorn.{u} n i = ⟨Λ[n, i], (complicialSimplexStratification n i).comap Λ[n, i].ι⟩ :=
  rfl

/-- Regular complicial horn inclusion `Λ^i[n] ⟶ Δ^i[n]` in `StratSSet`. -/
@[expose]
def complicialHornInclusion (n : ℕ) (i : Fin (n + 1)) :
    complicialHorn.{u} n i ⟶ complicialSimplex.{u} n i :=
  ⟨Λ[n, i].ι, le_rfl⟩

/-- Definitional unfolding of `complicialHornInclusion n i`. -/
lemma complicialHornInclusion_def (n : ℕ) (i : Fin (n + 1)) :
    complicialHornInclusion.{u} n i = ⟨Λ[n, i].ι, le_rfl⟩ :=
  rfl

/-- The underlying simplicial map of `complicialHornInclusion n i` is `Λ[n, i].ι`. -/
@[simp, grind =]
lemma complicialHornInclusion_map (n : ℕ) (i : Fin (n + 1)) :
    (complicialHornInclusion.{u} n i).map = Λ[n, i].ι :=
  rfl

/-- Every complicial horn inclusion `complicialHornInclusion n i` is a regular morphism. -/
lemma isRegular_complicialHornInclusion (n : ℕ) (i : Fin (n + 1)) :
    IsRegular (complicialHornInclusion.{u} n i) :=
  (isRegular_iff _).mpr fun _ _ ↦ Iff.rfl

/-- Every complicial horn inclusion `complicialHornInclusion n i` is a monomorphism in
`StratSSet`. -/
instance mono_complicialHornInclusion (n : ℕ) (i : Fin (n + 1)) :
    Mono (complicialHornInclusion.{u} n i) :=
  forget.mono_of_mono_map (inferInstanceAs (Mono Λ[n, i].ι))

/-- Entire complicial thinness-extension map `Δ^i[n]' ⟶ Δ^i[n]''` in `StratSSet`. -/
@[expose]
def complicialThinnessExtension (n : ℕ) (i : Fin (n + 1)) :
    complicialThinnessDomain.{u} n i ⟶ complicialThinnessCodomain.{u} n i :=
  ⟨𝟙 Δ[n], fun m _ hx ↦ le_complicialThinnessCodomain_strat n i m hx⟩

/-- Definitional unfolding of `complicialThinnessExtension n i`. -/
lemma complicialThinnessExtension_def (n : ℕ) (i : Fin (n + 1)) :
    complicialThinnessExtension.{u} n i =
      ⟨𝟙 Δ[n], fun m _ hx ↦ le_complicialThinnessCodomain_strat n i m hx⟩ :=
  rfl

/-- The underlying simplicial map of `complicialThinnessExtension n i` is `𝟙 Δ[n]`. -/
@[simp, grind =]
lemma complicialThinnessExtension_map (n : ℕ) (i : Fin (n + 1)) :
    (complicialThinnessExtension.{u} n i).map = 𝟙 Δ[n] :=
  rfl

/-- Every complicial thinness extension `complicialThinnessExtension n i` is an entire morphism. -/
lemma isEntire_complicialThinnessExtension (n : ℕ) (i : Fin (n + 1)) :
    IsEntire (complicialThinnessExtension.{u} n i) :=
  (isEntire_iff _).mpr (inferInstanceAs (IsIso (𝟙 (Δ[n] : SSet.{u}))))

/-- Every complicial thinness extension `complicialThinnessExtension n i` is a monomorphism in
`StratSSet`. -/
instance mono_complicialThinnessExtension (n : ℕ) (i : Fin (n + 1)) :
    Mono (complicialThinnessExtension.{u} n i) :=
  forget.mono_of_mono_map (inferInstanceAs (Mono (𝟙 (Δ[n] : SSet.{u}))))

/-- For `n ≤ 1`, no `0`-simplices are marked, so `complicialThinnessDomain n i` coincides with
`complicialSimplex n i`. -/
lemma complicialThinnessDomain_eq_complicialSimplex {n : ℕ} (hn : n ≤ 1) (i : Fin (n + 1)) :
    complicialThinnessDomain.{u} n i = complicialSimplex.{u} n i := by
  rw [complicialThinnessDomain_def, complicialSimplex_def]
  congr 1
  apply SSet.Stratification.ext
  intro m α
  rw [mem_complicialThinnessDomainStratification_iff, mem_complicialSimplexStratification_iff]
  refine ⟨fun ⟨hm, h⟩ ↦ ⟨hm, ?_⟩, fun ⟨hm, h⟩ ↦ ⟨hm, ?_⟩⟩
  · rcases h with hdeg | hrange | ⟨hm1, _⟩
    · exact Or.inl hdeg
    · exact Or.inr hrange
    · lia
  · rcases h with hdeg | hrange
    · exact Or.inl hdeg
    · exact Or.inr (Or.inl hrange)

/-- For `n ≤ 1`, no `0`-simplices are marked, so `complicialThinnessCodomain n i` coincides with
`complicialSimplex n i`. -/
lemma complicialThinnessCodomain_eq_complicialSimplex {n : ℕ} (hn : n ≤ 1) (i : Fin (n + 1)) :
    complicialThinnessCodomain.{u} n i = complicialSimplex.{u} n i := by
  rw [complicialThinnessCodomain_def, complicialSimplex_def]
  congr 1
  apply SSet.Stratification.ext
  intro m α
  rw [mem_complicialThinnessCodomainStratification_iff, mem_complicialSimplexStratification_iff]
  refine ⟨fun ⟨hm, h⟩ ↦ ⟨hm, ?_⟩, fun ⟨hm, h⟩ ↦ ⟨hm, ?_⟩⟩
  · rcases h with hdeg | hrange | hm1
    · exact Or.inl hdeg
    · exact Or.inr hrange
    · lia
  · rcases h with hdeg | hrange
    · exact Or.inl hdeg
    · exact Or.inr (Or.inl hrange)

/-- At `n = 0`, `complicialThinnessDomain 0 i` equals `complicialSimplex 0 i`. -/
lemma complicialThinnessDomain_zero (i : Fin 1) :
    complicialThinnessDomain.{u} 0 i = complicialSimplex.{u} 0 i :=
  complicialThinnessDomain_eq_complicialSimplex (Nat.zero_le 1) i

/-- At `n = 1`, `complicialThinnessDomain 1 i` equals `complicialSimplex 1 i`. -/
lemma complicialThinnessDomain_one (i : Fin 2) :
    complicialThinnessDomain.{u} 1 i = complicialSimplex.{u} 1 i :=
  complicialThinnessDomain_eq_complicialSimplex le_rfl i

/-- At `n = 0`, `complicialThinnessCodomain 0 i` equals `complicialSimplex 0 i`. -/
lemma complicialThinnessCodomain_zero (i : Fin 1) :
    complicialThinnessCodomain.{u} 0 i = complicialSimplex.{u} 0 i :=
  complicialThinnessCodomain_eq_complicialSimplex (Nat.zero_le 1) i

/-- At `n = 1`, `complicialThinnessCodomain 1 i` equals `complicialSimplex 1 i`. -/
lemma complicialThinnessCodomain_one (i : Fin 2) :
    complicialThinnessCodomain.{u} 1 i = complicialSimplex.{u} 1 i :=
  complicialThinnessCodomain_eq_complicialSimplex le_rfl i

private lemma arrow_mk_eq_id_of_eq {U V W : StratSSet.{u}} (u : U ⟶ V)
    (hU : U = W) (hV : V = W)
    (hmap : ∀ (hUW : U.obj = W.obj) (hVW : V.obj = W.obj),
      u.map = eqToHom hUW ≫ eqToHom hVW.symm) :
    Arrow.mk u = Arrow.mk (𝟙 W) := by
  subst hU
  subst hV
  have hu : u = 𝟙 V := hom_ext (by simpa using hmap rfl rfl)
  rw [hu]

/-- For `n ≤ 1` (in particular for `n = 0` and `n = 1`), the complicial thinness extension
`complicialThinnessExtension n i : Δ^i[n]' ⟶ Δ^i[n]''` equals `𝟙 (complicialSimplex n i)` in
`Arrow StratSSet`. -/
lemma arrow_mk_complicialThinnessExtension_eq_id {n : ℕ} (hn : n ≤ 1) (i : Fin (n + 1)) :
    Arrow.mk (complicialThinnessExtension.{u} n i) =
      Arrow.mk (𝟙 (complicialSimplex.{u} n i)) :=
  arrow_mk_eq_id_of_eq (complicialThinnessExtension.{u} n i)
    (complicialThinnessDomain_eq_complicialSimplex hn i)
    (complicialThinnessCodomain_eq_complicialSimplex hn i)
    fun hUW hVW ↦ by
      have h1 : hUW = rfl := Subsingleton.elim _ _
      have h2 : hVW = rfl := Subsingleton.elim _ _
      subst h1 h2
      exact (Category.comp_id (𝟙 Δ[n])).symm

/-- At `n = 0`, `complicialThinnessExtension 0 i` equals `𝟙 (complicialSimplex 0 i)` in
`Arrow StratSSet`. -/
lemma arrow_mk_complicialThinnessExtension_zero (i : Fin 1) :
    Arrow.mk (complicialThinnessExtension.{u} 0 i) =
      Arrow.mk (𝟙 (complicialSimplex.{u} 0 i)) :=
  arrow_mk_complicialThinnessExtension_eq_id (Nat.zero_le 1) i

/-- At `n = 1`, `complicialThinnessExtension 1 i` equals `𝟙 (complicialSimplex 1 i)` in
`Arrow StratSSet`. -/
lemma arrow_mk_complicialThinnessExtension_one (i : Fin 2) :
    Arrow.mk (complicialThinnessExtension.{u} 1 i) =
      Arrow.mk (𝟙 (complicialSimplex.{u} 1 i)) :=
  arrow_mk_complicialThinnessExtension_eq_id le_rfl i

/-- Heterogeneous equality between `complicialThinnessExtension n i` and
`𝟙 (complicialSimplex n i)` for `n ≤ 1`. -/
lemma complicialThinnessExtension_heq_id {n : ℕ} (hn : n ≤ 1) (i : Fin (n + 1)) :
    complicialThinnessExtension.{u} n i ≍ 𝟙 (complicialSimplex.{u} n i) :=
  congr_arg_heq Arrow.hom (arrow_mk_complicialThinnessExtension_eq_id hn i)

/-- For `n ≤ 1`, `complicialThinnessExtension n i` is an isomorphism in `StratSSet`. -/
lemma isIso_complicialThinnessExtension_of_le_one {n : ℕ} (hn : n ≤ 1) (i : Fin (n + 1)) :
    IsIso (complicialThinnessExtension.{u} n i) := by
  have h := arrow_mk_complicialThinnessExtension_eq_id.{u} hn i
  change IsIso (Arrow.mk (complicialThinnessExtension.{u} n i)).hom
  rw [h]
  exact inferInstanceAs (IsIso (𝟙 (complicialSimplex.{u} n i)))

end HornsAndThinnessExtensions

section FaceMarkings

private lemma stdSimplex_δ_notMem_degenerate (n : ℕ) (j : Fin (n + 2)) :
    (SSet.yonedaEquiv (SSet.stdSimplex.δ (n := n) j) :
      (Δ[n + 1] : SSet.{u}) _⦋n⦌) ∉ (Δ[n + 1] : SSet.{u}).degenerate n := by
  rw [← SSet.mem_nonDegenerate_iff_notMem_degenerate,
    SSet.stdSimplex.mem_nonDegenerate_iff_mono]
  change Mono (SimplexCategory.δ j)
  infer_instance

/-- An `m`-simplex of `Δ[n]` is marked in `complicialSimplex n i` iff `1 ≤ m` and either it is
degenerate or its vertex range contains `InHornNeighborhood i`. -/
@[grind =]
lemma isMarked_complicialSimplex_iff (n : ℕ) (i : Fin (n + 1)) {m : ℕ} (α : Δ[n] _⦋m⦌) :
    (complicialSimplex.{u} n i).IsMarked α ↔
      1 ≤ m ∧ (α ∈ Δ[n].degenerate m ∨
        ∀ i' : Fin (n + 1), InHornNeighborhood i i' → i' ∈ Set.range α) :=
  mem_complicialSimplexStratification_iff i α

/-- A non-degenerate `m`-simplex of `Δ[n]` is marked in `complicialSimplex n i` iff `1 ≤ m` and its
vertex range contains `InHornNeighborhood i`. -/
lemma nonDegenerate_isMarked_complicialSimplex_iff (n : ℕ) (i : Fin (n + 1)) {m : ℕ}
    (α : (Δ[n] : SSet.{u}).nonDegenerate m) :
    (complicialSimplex.{u} n i).IsMarked α.val ↔
      1 ≤ m ∧ ∀ i' : Fin (n + 1), InHornNeighborhood i i' → i' ∈ Set.range α.val := by
  have hnd : α.val ∉ Δ[n].degenerate m :=
    (Δ[n].mem_nonDegenerate_iff_notMem_degenerate α.val).mp α.property
  exact (isMarked_complicialSimplex_iff n i α.val).trans (by simp [hnd])

/-- For `n ≥ 1` and `i : Fin (n + 1)`, the top `n`-simplex `id_{[n]}` is marked in
`complicialSimplex n i`. -/
lemma isMarked_id_complicialSimplex {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) :
    (complicialSimplex.{u} n i).IsMarked (SSet.yonedaEquiv (𝟙 Δ[n])) :=
  (isMarked_complicialSimplex_iff n i (SSet.yonedaEquiv (𝟙 Δ[n]))).mpr
    ⟨hn, Or.inr fun i' _ ↦ ⟨i', rfl⟩⟩

/-- In `complicialSimplex (n + 2) i`, the `j`-th codimension-one face `d_j(id_{[n + 2]})` is marked
if and only if `j` does not belong to `InHornNeighborhood i`. -/
lemma isMarked_δ_complicialSimplex_iff (n : ℕ) (i j : Fin (n + 3)) :
    (complicialSimplex.{u} (n + 2) i).IsMarked
        (SSet.yonedaEquiv (SSet.stdSimplex.δ (n := n + 1) j)) ↔
      ¬ InHornNeighborhood i j := by
  have hnd := stdSimplex_δ_notMem_degenerate.{u} (n + 1) j
  refine (isMarked_complicialSimplex_iff (n + 2) i
    (SSet.yonedaEquiv (SSet.stdSimplex.δ (n := n + 1) j))).trans ⟨?_, ?_⟩
  · rintro ⟨_, hdeg | h⟩ hij
    · exact hnd hdeg
    · obtain ⟨k, hk⟩ := h j hij
      exact Fin.succAbove_ne j k hk
  · intro hj
    refine ⟨Nat.le_add_left 1 n, Or.inr fun i' hi' ↦ ?_⟩
    have hij' : i' ≠ j := fun heq ↦ hj (heq ▸ hi')
    change i' ∈ Set.range (Fin.succAbove j)
    rw [Fin.range_succAbove]
    exact hij'

/-- An `m`-simplex of `Δ[n]` is marked in `complicialThinnessDomain n i` iff `1 ≤ m` and either it
is degenerate, contains `InHornNeighborhood i`, or has `m + 1 = n` with `i` in its vertex range. -/
@[grind =]
lemma isMarked_complicialThinnessDomain_iff (n : ℕ) (i : Fin (n + 1)) {m : ℕ} (α : Δ[n] _⦋m⦌) :
    (complicialThinnessDomain.{u} n i).IsMarked α ↔
      1 ≤ m ∧ (α ∈ Δ[n].degenerate m ∨
        (∀ i' : Fin (n + 1), InHornNeighborhood i i' → i' ∈ Set.range α) ∨
          (m + 1 = n ∧ i ∈ Set.range α)) :=
  mem_complicialThinnessDomainStratification_iff i α

/-- In `complicialThinnessDomain (n + 2) i`, a codimension-one face `d_j(id_{[n + 2]})` is marked
if and only if `j ≠ i`. -/
lemma isMarked_δ_complicialThinnessDomain_iff (n : ℕ) (i j : Fin (n + 3)) :
    (complicialThinnessDomain.{u} (n + 2) i).IsMarked
        (SSet.yonedaEquiv (SSet.stdSimplex.δ (n := n + 1) j)) ↔
      j ≠ i := by
  have hnd := stdSimplex_δ_notMem_degenerate.{u} (n + 1) j
  refine (isMarked_complicialThinnessDomain_iff (n + 2) i
    (SSet.yonedaEquiv (SSet.stdSimplex.δ (n := n + 1) j))).trans ⟨?_, ?_⟩
  · rintro ⟨_, hdeg | hrange | ⟨_, hmem⟩⟩ hji
    · exact hnd hdeg
    · subst hji
      obtain ⟨k, hk⟩ := hrange j (inHornNeighborhood_self j)
      exact Fin.succAbove_ne j k hk
    · subst hji
      obtain ⟨k, hk⟩ := hmem
      exact Fin.succAbove_ne j k hk
  · intro hji
    refine ⟨Nat.le_add_left 1 n, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
    change i ∈ Set.range (Fin.succAbove j)
    rw [Fin.range_succAbove]
    exact Ne.symm hji

/-- An `m`-simplex of `Δ[n]` is marked in `complicialThinnessCodomain n i` iff `1 ≤ m` and either
it is degenerate, contains `InHornNeighborhood i`, or has `m + 1 = n`. -/
@[grind =]
lemma isMarked_complicialThinnessCodomain_iff (n : ℕ) (i : Fin (n + 1)) {m : ℕ}
    (α : Δ[n] _⦋m⦌) :
    (complicialThinnessCodomain.{u} n i).IsMarked α ↔
      1 ≤ m ∧ (α ∈ Δ[n].degenerate m ∨
        (∀ i' : Fin (n + 1), InHornNeighborhood i i' → i' ∈ Set.range α) ∨ m + 1 = n) :=
  mem_complicialThinnessCodomainStratification_iff i α

/-- In `complicialThinnessCodomain (n + 2) i`, every codimension-one face `d_j(id_{[n + 2]})` is
marked. -/
lemma isMarked_δ_complicialThinnessCodomain (n : ℕ) (i j : Fin (n + 3)) :
    (complicialThinnessCodomain.{u} (n + 2) i).IsMarked
      (SSet.yonedaEquiv (SSet.stdSimplex.δ (n := n + 1) j)) :=
  (isMarked_complicialThinnessCodomain_iff (n + 2) i
    (SSet.yonedaEquiv (SSet.stdSimplex.δ (n := n + 1) j))).mpr
    ⟨Nat.le_add_left 1 n, Or.inr (Or.inr rfl)⟩

/-- An `m`-simplex of `Λ[n, i]` is marked in `complicialHorn n i` iff `1 ≤ m` and either it is
degenerate in `Λ[n, i]` or its vertex range in `Fin (n + 1)` contains `InHornNeighborhood i`. -/
@[grind =]
lemma isMarked_complicialHorn_iff (n : ℕ) (i : Fin (n + 1)) {m : ℕ}
    (α : (Λ[n, i] : SSet.{u}) _⦋m⦌) :
    (complicialHorn.{u} n i).IsMarked α ↔
      1 ≤ m ∧ (α ∈ (Λ[n, i] : SSet.{u}).degenerate m ∨
        ∀ i' : Fin (n + 1), InHornNeighborhood i i' → i' ∈ Set.range α.val) := by
  refine (mem_complicialSimplexStratification_iff i (Λ[n, i].ι.app (op ⦋m⦌) α)).trans ⟨?_, ?_⟩
  · rintro ⟨hm, hdeg | hrange⟩
    · exact ⟨hm, Or.inl ((Λ[n, i].mem_degenerate_iff α).mpr hdeg)⟩
    · exact ⟨hm, Or.inr hrange⟩
  · rintro ⟨hm, hdeg | hrange⟩
    · exact ⟨hm, Or.inl ((Λ[n, i].mem_degenerate_iff α).mp hdeg)⟩
    · exact ⟨hm, Or.inr hrange⟩

end FaceMarkings

section ElementaryAnodyneExtensions

/-- Generating elementary complicial anodyne extensions in `StratSSet`:
1. Complicial horn inclusions `Λ^i[n] ⟶ Δ^i[n]` for all `n ≥ 1` and `i : Fin (n + 1)` (indexed as
   `n + 1` for `n : ℕ`);
2. Complicial thinness extensions `Δ^i[n]' ⟶ Δ^i[n]''` for all `n ≥ 2` and `i : Fin (n + 1)`
   (indexed as `n + 2` for `n : ℕ`). -/
inductive IsElementaryAnodyne : MorphismProperty StratSSet.{u}
  /-- Complicial horn inclusion `Λ^i[n + 1] ⟶ Δ^i[n + 1]` for `n : ℕ` and `i : Fin (n + 2)`. -/
  | horn (n : ℕ) (i : Fin (n + 2)) :
      IsElementaryAnodyne (complicialHornInclusion.{u} (n + 1) i)
  /-- Complicial thinness extension `Δ^i[n + 2]' ⟶ Δ^i[n + 2]''` for `n : ℕ` and
  `i : Fin (n + 3)`. -/
  | thinness (n : ℕ) (i : Fin (n + 3)) :
      IsElementaryAnodyne (complicialThinnessExtension.{u} (n + 2) i)

private lemma exists_nonDegenerate_isMarked_of_isElementaryAnodyne {X Y : StratSSet.{u}}
    {f : X ⟶ Y} (hf : IsElementaryAnodyne f) :
    ∃ (m : ℕ) (x : Y.obj _⦋m⦌), x ∉ Y.obj.degenerate m ∧ Y.IsMarked x := by
  rcases hf with ⟨n, i⟩ | ⟨n, i⟩
  · have hnd : (SSet.yonedaEquiv (𝟙 Δ[n + 1]) : (Δ[n + 1] : SSet.{u}) _⦋n + 1⦌) ∉
        (Δ[n + 1] : SSet.{u}).degenerate (n + 1) := by
      rw [← SSet.mem_nonDegenerate_iff_notMem_degenerate,
        SSet.stdSimplex.mem_nonDegenerate_iff_mono]
      change Mono (𝟙 ⦋n + 1⦌)
      infer_instance
    exact ⟨n + 1, SSet.yonedaEquiv (𝟙 Δ[n + 1]), hnd,
      isMarked_id_complicialSimplex (Nat.succ_pos n) i⟩
  · exact ⟨n + 1, SSet.yonedaEquiv (SSet.stdSimplex.δ (n := n + 1) 0),
      stdSimplex_δ_notMem_degenerate.{u} (n + 1) 0,
      isMarked_δ_complicialThinnessCodomain n i 0⟩

/-- No morphism into a minimally stratified simplicial set `flat.obj Z` is an elementary complicial
anodyne extension, because the codomain of every elementary anodyne possesses a marked
non-degenerate simplex. -/
lemma not_isElementaryAnodyne_to_flat {X : StratSSet.{u}} {Z : SSet.{u}}
    (f : X ⟶ flat.{u}.obj Z) : ¬ IsElementaryAnodyne f := by
  intro hf
  obtain ⟨m, x, hnd, hmark⟩ := exists_nonDegenerate_isMarked_of_isElementaryAnodyne hf
  exact hnd ((isMarked_flat_iff Z x).mp hmark)

/-- The identity morphism on `Δ[0]^♭` is not an elementary complicial anodyne extension. -/
lemma not_isElementaryAnodyne_id_flat_zero : ¬ IsElementaryAnodyne (𝟙 (flat.{u}.obj Δ[0])) :=
  not_isElementaryAnodyne_to_flat (𝟙 (flat.{u}.obj Δ[0]))

/-- The identity morphism on `Δ[1]^♭` (whose `0`-simplices are `[Nontrivial]`) is not an elementary
complicial anodyne extension. -/
lemma not_isElementaryAnodyne_id_flat_one : ¬ IsElementaryAnodyne (𝟙 (flat.{u}.obj Δ[1])) :=
  not_isElementaryAnodyne_to_flat (𝟙 (flat.{u}.obj Δ[1]))

/-- The `MorphismProperty` of elementary complicial anodyne extensions in `StratSSet`. -/
@[expose]
def elementaryAnodynes : MorphismProperty StratSSet.{u} :=
  IsElementaryAnodyne

/-- Definitional unfolding of `elementaryAnodynes`. -/
lemma elementaryAnodynes_def : elementaryAnodynes.{u} = IsElementaryAnodyne :=
  rfl

/-- Membership in `elementaryAnodynes` is equivalent to `IsElementaryAnodyne`. -/
@[simp, grind =]
lemma elementaryAnodynes_iff {X Y : StratSSet.{u}} (f : X ⟶ Y) :
    elementaryAnodynes f ↔ IsElementaryAnodyne f :=
  Iff.rfl

/-- Every elementary complicial anodyne extension in `StratSSet` is a monomorphism. -/
lemma elementaryAnodynes_le_monomorphisms :
    elementaryAnodynes.{u} ≤ MorphismProperty.monomorphisms StratSSet.{u} := by
  rintro _ _ _ (⟨n, i⟩ | ⟨n, i⟩) <;> rw [MorphismProperty.monomorphisms.iff] <;> infer_instance

/-- Complicial anodyne extensions in `StratSSet`, defined as the weakly saturated class generated by
the elementary complicial anodyne extensions. -/
@[expose]
def anodyneExtensions : MorphismProperty StratSSet.{u} :=
  saturatedClosure.{u} elementaryAnodynes.{u}

/-- Definitional unfolding of `anodyneExtensions`. -/
lemma anodyneExtensions_def :
    anodyneExtensions.{u} = saturatedClosure.{u} elementaryAnodynes.{u} :=
  rfl

/-- Membership characterization of `anodyneExtensions`. -/
@[grind =]
lemma anodyneExtensions_iff {X Y : StratSSet.{u}} (f : X ⟶ Y) :
    anodyneExtensions f ↔
      (MorphismProperty.transfiniteCompositions.{u}
        (MorphismProperty.coproducts.{u} elementaryAnodynes.{u}).pushouts).retracts f :=
  Iff.rfl

/-- Every elementary complicial anodyne extension is a complicial anodyne extension. -/
lemma elementaryAnodynes_le_anodyneExtensions :
    elementaryAnodynes.{u} ≤ anodyneExtensions.{u} :=
  le_saturatedClosure elementaryAnodynes

/-- Right lifting against `anodyneExtensions` agrees with right lifting against
`elementaryAnodynes`. -/
@[simp]
lemma rlp_anodyneExtensions : anodyneExtensions.{u}.rlp = elementaryAnodynes.{u}.rlp :=
  rlp_saturatedClosure elementaryAnodynes

/-- Complicial fibrations are morphisms in `StratSSet` having the right lifting property with
respect to all complicial anodyne extensions (equivalently, all elementary complicial anodyne
extensions). -/
@[expose]
def complicialFibrations : MorphismProperty StratSSet.{u} :=
  anodyneExtensions.{u}.rlp

/-- Definitional unfolding of `complicialFibrations`. -/
lemma complicialFibrations_def : complicialFibrations.{u} = anodyneExtensions.{u}.rlp :=
  rfl

/-- A morphism is a complicial fibration iff it has the right lifting property against
`elementaryAnodynes`. -/
@[simp, grind =]
lemma complicialFibrations_iff {X Y : StratSSet.{u}} (f : X ⟶ Y) :
    complicialFibrations f ↔ elementaryAnodynes.{u}.rlp f := by
  rw [complicialFibrations_def, rlp_anodyneExtensions]

/-- Every identity morphism in `StratSSet` is a complicial fibration. -/
lemma complicialFibrations_id (X : StratSSet.{u}) : complicialFibrations (𝟙 X) :=
  (complicialFibrations_iff (𝟙 X)).mpr fun _ _ _ _ ↦ inferInstance

/-- The complicial thinness extension `Δ^1[2]' ⟶ Δ^1[2]''` is not a complicial fibration, since its
codomain marks the `1`-st edge `d_1(id_{[2]})` while its domain does not. -/
lemma not_complicialFibrations_complicialThinnessExtension_two_one :
    ¬ complicialFibrations (complicialThinnessExtension.{u} 2 1) := by
  intro hfib
  have hrlp : HasLiftingProperty (complicialThinnessExtension.{u} 2 1)
      (complicialThinnessExtension.{u} 2 1) :=
    (complicialFibrations_iff _).mp hfib _ (IsElementaryAnodyne.thinness 0 1)
  let sq : CommSq (𝟙 (complicialThinnessDomain.{u} 2 1))
      (complicialThinnessExtension.{u} 2 1) (complicialThinnessExtension.{u} 2 1)
      (𝟙 (complicialThinnessCodomain.{u} 2 1)) := ⟨rfl⟩
  let d1 : (Δ[2] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (SSet.stdSimplex.δ (n := 1) (1 : Fin 3))
  have hd1 : (sq.lift.map.app (op ⦋1⦌) d1 : (Δ[2] : SSet.{u}) _⦋1⦌) = d1 :=
    congr_arg (fun f : complicialThinnessCodomain.{u} 2 1 ⟶ complicialThinnessCodomain.{u} 2 1 ↦
      (f.map.app (op ⦋1⦌) d1 : (Δ[2] : SSet.{u}) _⦋1⦌)) sq.fac_right
  have hmark : (complicialThinnessDomain.{u} 2 1).IsMarked d1 :=
    hd1 ▸ sq.lift.map_marked (isMarked_δ_complicialThinnessCodomain.{u} 0 1 1)
  exact (isMarked_δ_complicialThinnessDomain_iff 0 1 1).mp hmark rfl

end ElementaryAnodyneExtensions

section ComplicialSetPredicates

/-- A stratified simplicial set `X` is a *weak complicial set* (or *complicial set* in Verity's
terminology) if for every terminal object `T` in `StratSSet`, the unique morphism `X ⟶ T` has the
right lifting property against `elementaryAnodynes`. -/
@[expose]
def IsComplicial (X : StratSSet.{u}) : Prop :=
  ∀ ⦃T : StratSSet.{u}⦄ (hT : Limits.IsTerminal T), elementaryAnodynes.{u}.rlp (hT.from X)

/-- `X` is a weak complicial set iff `X ⟶ T` has the right lifting property against
`elementaryAnodynes` for every terminal object `T` in `StratSSet`. -/
@[grind =]
lemma isComplicial_iff (X : StratSSet.{u}) :
    IsComplicial X ↔
      ∀ ⦃T : StratSSet.{u}⦄ (hT : Limits.IsTerminal T), elementaryAnodynes.{u}.rlp (hT.from X) :=
  Iff.rfl

/-- Unique lifting property (orthogonality `i ⊥ p`) in `StratSSet`: every commutative square from
`i : A ⟶ B` to `p : X ⟶ Y` admits a unique diagonal filler `B ⟶ X`. -/
@[expose]
def HasUniqueLiftingProperty {A B X Y : StratSSet.{u}} (i : A ⟶ B) (p : X ⟶ Y) : Prop :=
  ∀ ⦃f : A ⟶ X⦄ ⦃g : B ⟶ Y⦄ (sq : CommSq f i p g), Nonempty (Unique sq.LiftStruct)

/-- `i` has the unique left lifting property against `p` iff every commutative square from `i` to
`p` has a unique diagonal filler. -/
@[grind =]
lemma hasUniqueLiftingProperty_iff {A B X Y : StratSSet.{u}} (i : A ⟶ B) (p : X ⟶ Y) :
    HasUniqueLiftingProperty i p ↔
      ∀ ⦃f : A ⟶ X⦄ ⦃g : B ⟶ Y⦄ (sq : CommSq f i p g), Nonempty (Unique sq.LiftStruct) :=
  Iff.rfl

/-- Unique lifting implies ordinary `HasLiftingProperty`. -/
lemma HasUniqueLiftingProperty.hasLiftingProperty {A B X Y : StratSSet.{u}} {i : A ⟶ B}
    {p : X ⟶ Y} (h : HasUniqueLiftingProperty i p) : HasLiftingProperty i p :=
  ⟨fun sq ↦ ⟨⟨(h sq).some.default⟩⟩⟩

/-- Every identity morphism `𝟙 A` has the unique left lifting property against any morphism `p`. -/
lemma hasUniqueLiftingProperty_id_left (A : StratSSet.{u}) {X Y : StratSSet.{u}} (p : X ⟶ Y) :
    HasUniqueLiftingProperty (𝟙 A) p := by
  intro f _ sq
  refine ⟨{ default := { l := f, fac_left := Category.id_comp f, fac_right := sq.w }
            uniq := fun s ↦ CommSq.LiftStruct.ext ?_ }⟩
  simpa using s.fac_left

/-- For `n ≤ 1`, `complicialThinnessExtension n i` has the left lifting property against every
morphism `p` in `StratSSet`. -/
lemma hasLiftingProperty_complicialThinnessExtension_of_le_one {n : ℕ} (hn : n ≤ 1)
    (i : Fin (n + 1)) {X Y : StratSSet.{u}} (p : X ⟶ Y) :
    HasLiftingProperty (complicialThinnessExtension.{u} n i) p := by
  have h := arrow_mk_complicialThinnessExtension_eq_id.{u} hn i
  change HasLiftingProperty (Arrow.mk (complicialThinnessExtension.{u} n i)).hom p
  rw [h]
  exact inferInstanceAs (HasLiftingProperty (𝟙 (complicialSimplex.{u} n i)) p)

/-- For `n ≤ 1`, `complicialThinnessExtension n i` has the unique left lifting property against
every morphism `p` in `StratSSet`. -/
lemma hasUniqueLiftingProperty_complicialThinnessExtension_of_le_one {n : ℕ} (hn : n ≤ 1)
    (i : Fin (n + 1)) {X Y : StratSSet.{u}} (p : X ⟶ Y) :
    HasUniqueLiftingProperty (complicialThinnessExtension.{u} n i) p := by
  have h := arrow_mk_complicialThinnessExtension_eq_id.{u} hn i
  change HasUniqueLiftingProperty (Arrow.mk (complicialThinnessExtension.{u} n i)).hom p
  rw [h]
  exact hasUniqueLiftingProperty_id_left (complicialSimplex.{u} n i) p

/-- Because `complicialThinnessExtension 1 i` is the identity morphism on `complicialSimplex 1 i`,
having the right lifting property against `complicialThinnessExtension (n + 1) i` for all `n ≥ 0`
is equivalent to having the right lifting property against `complicialThinnessExtension (n + 2) i`
for all `n ≥ 0`. -/
lemma hasLiftingProperty_complicialThinnessExtension_succ_iff {X Y : StratSSet.{u}} (p : X ⟶ Y) :
    (∀ (n : ℕ) (i : Fin (n + 2)),
      HasLiftingProperty (complicialThinnessExtension.{u} (n + 1) i) p) ↔
    (∀ (n : ℕ) (i : Fin (n + 3)),
      HasLiftingProperty (complicialThinnessExtension.{u} (n + 2) i) p) := by
  refine ⟨fun h n i ↦ h (n + 1) i, fun h n i ↦ ?_⟩
  cases n with
  | zero => exact hasLiftingProperty_complicialThinnessExtension_of_le_one le_rfl i p
  | succ m => exact h m i

/-- Unique-lifting counterpart of `hasLiftingProperty_complicialThinnessExtension_succ_iff`:
unique right lifting against `complicialThinnessExtension (n + 1) i` for all `n ≥ 0` is equivalent
to unique right lifting against `complicialThinnessExtension (n + 2) i` for all `n ≥ 0`. -/
lemma hasUniqueLiftingProperty_complicialThinnessExtension_succ_iff {X Y : StratSSet.{u}}
    (p : X ⟶ Y) :
    (∀ (n : ℕ) (i : Fin (n + 2)),
      HasUniqueLiftingProperty (complicialThinnessExtension.{u} (n + 1) i) p) ↔
    (∀ (n : ℕ) (i : Fin (n + 3)),
      HasUniqueLiftingProperty (complicialThinnessExtension.{u} (n + 2) i) p) := by
  refine ⟨fun h n i ↦ h (n + 1) i, fun h n i ↦ ?_⟩
  cases n with
  | zero => exact hasUniqueLiftingProperty_complicialThinnessExtension_of_le_one le_rfl i p
  | succ m => exact h m i

/-- The boundary inclusion `(∂Δ[0])^♭ ⟶ Δ[0]^♭` does not have the unique left lifting property
against `Δ[1]^♭ ⟶ Δ[0]^♭`, since `Δ[1]` has two distinct `0`-simplices `0 ≠ 1`. -/
lemma not_hasUniqueLiftingProperty_boundary_zero_stdSimplex_one :
    ¬ HasUniqueLiftingProperty (boundaryFlatInclusion.{u} 0)
        (flat.{u}.map (SSet.const (X := (Δ[1] : SSet.{u})) (Y := Δ[0])
          (SSet.stdSimplex.obj₀Equiv.symm 0))) := by
  intro h
  let p := flat.{u}.map (SSet.const (X := (Δ[1] : SSet.{u})) (Y := Δ[0])
    (SSet.stdSimplex.obj₀Equiv.symm 0))
  let l₀ : flat.{u}.obj Δ[0] ⟶ flat.{u}.obj Δ[1] :=
    flat.map (SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm 0))
  let l₁ : flat.{u}.obj Δ[0] ⟶ flat.{u}.obj Δ[1] :=
    flat.map (SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm 1))
  let f : flat.{u}.obj ∂Δ[0] ⟶ flat.{u}.obj Δ[1] := boundaryFlatInclusion 0 ≫ l₀
  have hterm : ∀ (A : SSet.{u}) (g₁ g₂ : A ⟶ Δ[0]), g₁ = g₂ := fun _ _ _ ↦ by
    ext ⟨m⟩ x
    exact SSet.stdSimplex.ext _ _ fun k ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  have hsq_eq : f ≫ p = boundaryFlatInclusion 0 ≫ 𝟙 (flat.{u}.obj Δ[0]) :=
    hom_ext (hterm _ _ _)
  let sq : CommSq f (boundaryFlatInclusion.{u} 0) p (𝟙 (flat.{u}.obj Δ[0])) := ⟨hsq_eq⟩
  obtain ⟨u⟩ := h sq
  let s₀ : sq.LiftStruct :=
    { l := l₀
      fac_left := rfl
      fac_right := hom_ext (hterm _ _ _) }
  let s₁ : sq.LiftStruct :=
    { l := l₁
      fac_left := hom_ext <| by
        ext ⟨d⟩ ⟨x, hx⟩
        exact False.elim (SSet.boundary_zero.le _ hx)
      fac_right := hom_ext (hterm _ _ _) }
  have heq : l₀.map = l₁.map :=
    congr_arg Hom.map (congr_arg CommSq.LiftStruct.l ((u.uniq s₀).trans (u.uniq s₁).symm))
  have h01 : (0 : Fin 2) = 1 :=
    Equiv.injective SSet.stdSimplex.obj₀Equiv.symm
      (Equiv.injective SSet.yonedaEquiv.symm heq)
  exact Fin.zero_ne_one h01

/-- A stratified simplicial set `X` is a *strict complicial set* if for every terminal object `T`
in `StratSSet`, the unique morphism `X ⟶ T` has the unique right lifting property against all
elementary complicial anodyne extensions. -/
@[expose]
def IsStrictComplicial (X : StratSSet.{u}) : Prop :=
  ∀ ⦃T : StratSSet.{u}⦄ (hT : Limits.IsTerminal T) ⦃A B : StratSSet.{u}⦄ (i : A ⟶ B),
    elementaryAnodynes.{u} i → HasUniqueLiftingProperty i (hT.from X)

/-- `X` is a strict complicial set iff `X ⟶ T` has the unique right lifting property against
`elementaryAnodynes` for every terminal object `T` in `StratSSet`. -/
@[grind =]
lemma isStrictComplicial_iff (X : StratSSet.{u}) :
    IsStrictComplicial X ↔
      ∀ ⦃T : StratSSet.{u}⦄ (hT : Limits.IsTerminal T) ⦃A B : StratSSet.{u}⦄ (i : A ⟶ B),
        elementaryAnodynes.{u} i → HasUniqueLiftingProperty i (hT.from X) :=
  Iff.rfl

/-- Every strict complicial set is a weak complicial set. -/
lemma IsStrictComplicial.isComplicial {X : StratSSet.{u}} (h : IsStrictComplicial X) :
    IsComplicial X :=
  fun _ hT _ _ i hi ↦ (h hT i hi).hasLiftingProperty

end ComplicialSetPredicates

end PaperLib.StratSSet
