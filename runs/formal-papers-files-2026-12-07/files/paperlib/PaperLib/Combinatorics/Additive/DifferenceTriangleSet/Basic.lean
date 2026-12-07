module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Difference Triangle Sets: Positive Differences, Scopes, and Families

This module develops the foundational finite-set infrastructure for Difference Triangle Sets
(DTS) on `ℕ` under standard Lean axioms:

1. **Positive difference finsets (`PaperLib.Combinatorics.posDiffFinset`)**: the finite set
   `{b - a | a ∈ T, b ∈ T, a < b}` for `T : Finset ℕ`, with membership and positivity APIs,
   monotonicity, shift invariance (`posDiffFinset_image_add_left`,
   `posDiffFinset_image_add_right`), the triangular cardinality bound
   `#(posDiffFinset T) ≤ (#T).choose 2`, the distinct-difference equality characterization
   `card_posDiffFinset_eq_choose_two_iff`, and interval containment.
2. **Set and family scopes (`PaperLib.Combinatorics.setScope`,
   `PaperLib.Combinatorics.familyScope`)**: the maximum element `T.sup id` of a finite subset of
   `ℕ` and the supremum `Finset.univ.sup (setScope ∘ T)` over an indexed family, together with
   `max'` characterizations, monotonicity, `Equiv` reindexing, and unit-shift behavior.
3. **Difference triangle set predicates (`PaperLib.Combinatorics.IsWeakDTS`,
   `PaperLib.Combinatorics.IsDTS`, `PaperLib.Combinatorics.IsStrongDTS`,
   `PaperLib.Combinatorics.IsFullStrongDTS`)**: weak DTSs (intra-set distinct differences), DTSs
   (pairwise disjoint positive difference sets across blocks), strong `(w, M)`-DTSs (differences
   contained in `Finset.Icc 1 M`), and full strong `(w, M)`-DTSs (differences partitioning
   `Finset.Icc 1 M`), with shift invariance, `Equiv` reindexing, counting identity
   `Fintype.card ι * w.choose 2 = M`, and `0`-based / `1`-based scope and extremal-element
   theorems.

## Main definitions

- `PaperLib.Combinatorics.posDiffFinset`: the finset `{b - a | a ∈ T, b ∈ T, a < b}`.
- `PaperLib.Combinatorics.setScope`, `PaperLib.Combinatorics.familyScope`: maximum element of a
  finite subset of `ℕ` and supremum of set scopes over an indexed family.
- `PaperLib.Combinatorics.IsWeakDTS`, `PaperLib.Combinatorics.IsDTS`,
  `PaperLib.Combinatorics.IsStrongDTS`, `PaperLib.Combinatorics.IsFullStrongDTS`: weak, standard,
  strong, and full strong difference triangle set predicates.

## Main results

- `PaperLib.Combinatorics.posDiffFinset_def`, `PaperLib.Combinatorics.mem_posDiffFinset_iff`,
  `PaperLib.Combinatorics.sub_mem_posDiffFinset`, `PaperLib.Combinatorics.pos_of_mem_posDiffFinset`,
  `PaperLib.Combinatorics.posDiffFinset_empty`, `PaperLib.Combinatorics.posDiffFinset_singleton`,
  `PaperLib.Combinatorics.posDiffFinset_mono`,
  `PaperLib.Combinatorics.posDiffFinset_image_add_left`,
  `PaperLib.Combinatorics.posDiffFinset_image_add_right`,
  `PaperLib.Combinatorics.card_posDiffFinset_le`,
  `PaperLib.Combinatorics.card_posDiffFinset_eq_choose_two_iff`,
  `PaperLib.Combinatorics.posDiffFinset_subset_Icc_of_subset_Icc`.
- `PaperLib.Combinatorics.setScope_def`, `PaperLib.Combinatorics.setScope_empty`,
  `PaperLib.Combinatorics.setScope_singleton`, `PaperLib.Combinatorics.le_setScope`,
  `PaperLib.Combinatorics.setScope_le_iff`, `PaperLib.Combinatorics.setScope_eq_max'`,
  `PaperLib.Combinatorics.setScope_mono`, `PaperLib.Combinatorics.setScope_image_add_one`,
  `PaperLib.Combinatorics.familyScope_def`, `PaperLib.Combinatorics.setScope_le_familyScope`,
  `PaperLib.Combinatorics.familyScope_le_iff`, `PaperLib.Combinatorics.familyScope_comp_equiv`,
  `PaperLib.Combinatorics.familyScope_image_add_one`.
- `PaperLib.Combinatorics.isWeakDTS_def`, `PaperLib.Combinatorics.isWeakDTS_iff`,
  `PaperLib.Combinatorics.isDTS_def`, `PaperLib.Combinatorics.isDTS_iff`,
  `PaperLib.Combinatorics.isStrongDTS_def`, `PaperLib.Combinatorics.isStrongDTS_iff`,
  `PaperLib.Combinatorics.isFullStrongDTS_def`, `PaperLib.Combinatorics.isFullStrongDTS_iff`,
  `PaperLib.Combinatorics.IsFullStrongDTS.isStrongDTS`,
  `PaperLib.Combinatorics.IsStrongDTS.isDTS`, `PaperLib.Combinatorics.IsDTS.isWeakDTS`.
- `PaperLib.Combinatorics.isWeakDTS_image_add_right`,
  `PaperLib.Combinatorics.isDTS_image_add_right`,
  `PaperLib.Combinatorics.isStrongDTS_image_add_right`,
  `PaperLib.Combinatorics.isFullStrongDTS_image_add_right`,
  `PaperLib.Combinatorics.isWeakDTS_comp_equiv`, `PaperLib.Combinatorics.isDTS_comp_equiv`,
  `PaperLib.Combinatorics.isStrongDTS_comp_equiv`,
  `PaperLib.Combinatorics.isFullStrongDTS_comp_equiv`,
  `PaperLib.Combinatorics.IsStrongDTS.card_mul_choose_two_le`,
  `PaperLib.Combinatorics.IsFullStrongDTS.card_mul_choose_two_eq`,
  `PaperLib.Combinatorics.IsStrongDTS.familyScope_le_of_subset_Iic`,
  `PaperLib.Combinatorics.IsStrongDTS.familyScope_le_of_subset_Icc_one`,
  `PaperLib.Combinatorics.IsFullStrongDTS.zero_mem_and_mem_of_subset_Iic`,
  `PaperLib.Combinatorics.IsFullStrongDTS.one_mem_and_add_one_mem_of_subset_Icc`,
  `PaperLib.Combinatorics.IsFullStrongDTS.familyScope_eq_of_subset_Iic`,
  `PaperLib.Combinatorics.IsFullStrongDTS.familyScope_eq_add_one_of_subset_Icc`.

## References

- T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006,
  `doi:10.1017/cbo9780511755149`.
- T. Beth, D. Jungnickel, and H. Lenz, *Design Theory*, Cambridge University Press, 1999,
  `doi:10.1017/cbo9780511549533`.
- T. Kløve, *Bounds on the size of optimal difference triangle sets*, IEEE Transactions on
  Information Theory **34** (1988), no. 2, 355–361, `doi:10.1109/18.2652`.
- T. Kløve, *Bounds and construction for difference triangle sets*, IEEE Transactions on
  Information Theory **35** (1989), no. 4, 879–886, `doi:10.1109/18.32165`.
- J. B. Shearer, *Some new optimum Golomb rulers*, IEEE Transactions on Information Theory **36**
  (1990), no. 1, 183–184, `doi:10.1109/18.50388`.
- Z. Chen, P. Fan, and F. Jin, *Disjoint difference sets, difference triangle sets, and related
  codes*, IEEE Transactions on Information Theory **38** (1992), no. 2, 518–522,
  `doi:10.1109/18.119715`.

## Tags

difference triangle set, Sidon set, Golomb ruler, positive differences, additive combinatorics
-/

public section

namespace PaperLib.Combinatorics

open scoped Finset

/-! ### 1. Positive Difference Finsets -/

section PosDiffFinset

/-- The finite set `{b - a | a ∈ T, b ∈ T, a < b}` of positive differences of `T : Finset ℕ`. -/
@[expose]
def posDiffFinset (T : Finset ℕ) : Finset ℕ :=
  ((T ×ˢ T).filter fun p ↦ p.1 < p.2).image fun p ↦ p.2 - p.1

/-- Definitional equality for `PaperLib.Combinatorics.posDiffFinset`. -/
theorem posDiffFinset_def (T : Finset ℕ) :
    posDiffFinset T = ((T ×ˢ T).filter fun p ↦ p.1 < p.2).image fun p ↦ p.2 - p.1 :=
  rfl

/-- Membership characterization for `PaperLib.Combinatorics.posDiffFinset`. -/
@[grind =]
theorem mem_posDiffFinset_iff {T : Finset ℕ} {d : ℕ} :
    d ∈ posDiffFinset T ↔ ∃ a ∈ T, ∃ b ∈ T, a < b ∧ b - a = d := by
  rw [posDiffFinset_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hp, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨a, hp.1.1, b, hp.1.2, hp.2, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩

/-- Every positive difference `b - a` with `a ∈ T`, `b ∈ T`, and `a < b` belongs to
`PaperLib.Combinatorics.posDiffFinset T`. -/
theorem sub_mem_posDiffFinset {T : Finset ℕ} {a b : ℕ} (ha : a ∈ T) (hb : b ∈ T) (hab : a < b) :
    b - a ∈ posDiffFinset T :=
  mem_posDiffFinset_iff.mpr ⟨a, ha, b, hb, hab, rfl⟩

/-- Every element of `PaperLib.Combinatorics.posDiffFinset T` is strictly positive. -/
theorem pos_of_mem_posDiffFinset {T : Finset ℕ} {d : ℕ} (hd : d ∈ posDiffFinset T) : 0 < d := by
  rcases mem_posDiffFinset_iff.mp hd with ⟨a, _, b, _, hab, rfl⟩
  omega

/-- The positive difference finset of `∅` is `∅`. -/
@[simp]
theorem posDiffFinset_empty : posDiffFinset ∅ = ∅ := by
  ext d
  simp [mem_posDiffFinset_iff]

/-- The positive difference finset of a singleton `{a}` is `∅`. -/
@[simp]
theorem posDiffFinset_singleton (a : ℕ) : posDiffFinset {a} = ∅ := by
  ext d
  simp [mem_posDiffFinset_iff]

/-- Monotonicity of `PaperLib.Combinatorics.posDiffFinset` under finset inclusion. -/
theorem posDiffFinset_mono {S T : Finset ℕ} (hST : S ⊆ T) :
    posDiffFinset S ⊆ posDiffFinset T := by
  intro d hd
  rcases mem_posDiffFinset_iff.mp hd with ⟨a, ha, b, hb, hab, rfl⟩
  exact sub_mem_posDiffFinset (hST ha) (hST hb) hab

/-- Left translation invariance of `PaperLib.Combinatorics.posDiffFinset`. -/
@[simp]
theorem posDiffFinset_image_add_left (T : Finset ℕ) (k : ℕ) :
    posDiffFinset (T.image (k + ·)) = posDiffFinset T := by
  ext d
  simp only [mem_posDiffFinset_iff, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab, rfl⟩
    exact ⟨a, ha, b, hb, by omega, by omega⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    exact ⟨k + a, ⟨a, ha, rfl⟩, k + b, ⟨b, hb, rfl⟩, by omega, by omega⟩

/-- Right translation invariance of `PaperLib.Combinatorics.posDiffFinset` (bridging `0`-based
and `1`-based conventions). -/
@[simp]
theorem posDiffFinset_image_add_right (T : Finset ℕ) (k : ℕ) :
    posDiffFinset (T.image (· + k)) = posDiffFinset T := by
  ext d
  simp only [mem_posDiffFinset_iff, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab, rfl⟩
    exact ⟨a, ha, b, hb, by omega, by omega⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    exact ⟨a + k, ⟨a, ha, rfl⟩, b + k, ⟨b, hb, rfl⟩, by omega, by omega⟩

private lemma card_filter_lt_product (T : Finset ℕ) :
    #((T ×ˢ T).filter fun p ↦ p.1 < p.2) = (#T).choose 2 := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    let P : ℕ × ℕ → Prop := fun p ↦ p.1 < p.2
    let f : ℕ → ℕ × ℕ := fun x ↦ if x < a then (x, a) else (a, x)
    have hunion : (insert a s ×ˢ insert a s).filter P =
        ((s ×ˢ s).filter P) ∪ s.image f := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union,
        Finset.mem_image, P]
      constructor
      · rintro ⟨⟨rfl | hu, rfl | hv⟩, huv⟩
        · omega
        · right
          refine ⟨v, hv, ?_⟩
          dsimp only [f]
          rw [ite_eq_right (by omega)]
        · right
          refine ⟨u, hu, ?_⟩
          dsimp only [f]
          rw [ite_eq_left huv]
        · exact Or.inl ⟨⟨hu, hv⟩, huv⟩
      · rintro (⟨⟨hu, hv⟩, huv⟩ | ⟨x, hx, hfx⟩)
        · exact ⟨⟨Or.inr hu, Or.inr hv⟩, huv⟩
        · have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
          dsimp only [f] at hfx
          split_ifs at hfx with hlt
          · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hfx
            exact ⟨⟨Or.inr hx, Or.inl rfl⟩, hlt⟩
          · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hfx
            exact ⟨⟨Or.inl rfl, Or.inr hx⟩, by omega⟩
    have hdisj : Disjoint ((s ×ˢ s).filter P) (s.image f) := by
      rw [Finset.disjoint_left]
      rintro ⟨u, v⟩ huv1 huv2
      rw [Finset.mem_filter, Finset.mem_product] at huv1
      rcases Finset.mem_image.mp huv2 with ⟨x, _, hfx⟩
      dsimp only [f] at hfx
      split_ifs at hfx <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hfx
      · exact ha huv1.1.2
      · exact ha huv1.1.1
    have hinj : Set.InjOn f s := by
      intro x hx y hy hxy
      have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
      have hya : y ≠ a := fun h ↦ ha (h ▸ hy)
      dsimp only [f] at hxy
      split_ifs at hxy with h1 h2 h2
      · exact (Prod.ext_iff.mp hxy).1
      · exact absurd (Prod.ext_iff.mp hxy).1 hxa
      · exact absurd (Prod.ext_iff.mp hxy).1.symm hya
      · exact (Prod.ext_iff.mp hxy).2
    rw [hunion, Finset.card_union_of_disjoint hdisj, ih, Finset.card_image_of_injOn hinj,
      Finset.card_insert_of_notMem ha, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

/-- A finite set `T : Finset ℕ` has at most `(#T).choose 2` positive differences. -/
theorem card_posDiffFinset_le (T : Finset ℕ) : #(posDiffFinset T) ≤ (#T).choose 2 := by
  rw [posDiffFinset_def, ← card_filter_lt_product T]
  exact Finset.card_image_le

/-- A finite set `T : Finset ℕ` attains `#(posDiffFinset T) = (#T).choose 2` if and only if all
positive differences `b - a` (`a < b`, `a, b ∈ T`) are pairwise distinct. -/
theorem card_posDiffFinset_eq_choose_two_iff (T : Finset ℕ) :
    #(posDiffFinset T) = (#T).choose 2 ↔
      ∀ a₁ ∈ T, ∀ b₁ ∈ T, a₁ < b₁ → ∀ a₂ ∈ T, ∀ b₂ ∈ T, a₂ < b₂ →
        b₁ - a₁ = b₂ - a₂ → a₁ = a₂ ∧ b₁ = b₂ := by
  rw [posDiffFinset_def, ← card_filter_lt_product T, Finset.card_image_iff]
  constructor
  · intro hinj a₁ ha₁ b₁ hb₁ hab₁ a₂ ha₂ b₂ hb₂ hab₂ hdiff
    have hp₁ : (a₁, b₁) ∈ (T ×ˢ T).filter fun p ↦ p.1 < p.2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha₁, hb₁⟩, hab₁⟩
    have hp₂ : (a₂, b₂) ∈ (T ×ˢ T).filter fun p ↦ p.1 < p.2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha₂, hb₂⟩, hab₂⟩
    exact Prod.ext_iff.mp (hinj hp₁ hp₂ hdiff)
  · intro h p₁ hp₁ p₂ hp₂ hdiff
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    exact Prod.ext_iff.mpr
      (h p₁.1 hp₁.1.1 p₁.2 hp₁.1.2 hp₁.2 p₂.1 hp₂.1.1 p₂.2 hp₂.1.2 hp₂.2 hdiff)

/-- If `T ⊆ Finset.Icc a b`, then every positive difference of `T` lies in
`Finset.Icc 1 (b - a)`. -/
theorem posDiffFinset_subset_Icc_of_subset_Icc {T : Finset ℕ} {a b : ℕ}
    (hT : T ⊆ Finset.Icc a b) : posDiffFinset T ⊆ Finset.Icc 1 (b - a) := by
  intro d hd
  rcases mem_posDiffFinset_iff.mp hd with ⟨u, hu, v, hv, huv, rfl⟩
  have hu_icc := Finset.mem_Icc.mp (hT hu)
  have hv_icc := Finset.mem_Icc.mp (hT hv)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

end PosDiffFinset

/-! ### 2. Set Scope and Family Scope -/

section Scope

/-- The scope (maximum element, or `0` if empty) of a finite subset `T : Finset ℕ`. -/
@[expose]
def setScope (T : Finset ℕ) : ℕ :=
  T.sup id

/-- Definitional equality for `PaperLib.Combinatorics.setScope`. -/
theorem setScope_def (T : Finset ℕ) : setScope T = T.sup id :=
  rfl

/-- The scope of `∅` is `0`. -/
@[simp]
theorem setScope_empty : setScope ∅ = 0 :=
  rfl

/-- The scope of a singleton `{a}` is `a`. -/
@[simp]
theorem setScope_singleton (a : ℕ) : setScope {a} = a :=
  Finset.sup_singleton

/-- Every element of `T` is bounded above by `PaperLib.Combinatorics.setScope T`. -/
theorem le_setScope {T : Finset ℕ} {a : ℕ} (ha : a ∈ T) : a ≤ setScope T :=
  Finset.le_sup (f := id) ha

/-- Upper-bound characterization for `PaperLib.Combinatorics.setScope T`. -/
theorem setScope_le_iff {T : Finset ℕ} {M : ℕ} : setScope T ≤ M ↔ ∀ a ∈ T, a ≤ M :=
  Finset.sup_le_iff

/-- For a nonempty finset `T : Finset ℕ`, `PaperLib.Combinatorics.setScope T` coincides with
`T.max'`. -/
theorem setScope_eq_max' {T : Finset ℕ} (hT : T.Nonempty) : setScope T = T.max' hT :=
  le_antisymm (setScope_le_iff.mpr fun a ha ↦ T.le_max' a ha)
    (T.max'_le hT (setScope T) fun _ ha ↦ le_setScope ha)

/-- Monotonicity of `PaperLib.Combinatorics.setScope` under finset inclusion. -/
theorem setScope_mono {S T : Finset ℕ} (hST : S ⊆ T) : setScope S ≤ setScope T :=
  Finset.sup_mono hST

/-- Shifting a nonempty finset `T : Finset ℕ` by `+ 1` increases
`PaperLib.Combinatorics.setScope` by `1`. -/
theorem setScope_image_add_one {T : Finset ℕ} (hT : T.Nonempty) :
    setScope (T.image (· + 1)) = setScope T + 1 := by
  refine le_antisymm ?_ ?_
  · rw [setScope_le_iff]
    rintro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Nat.add_le_add_right (le_setScope hx) 1
  · rw [setScope_eq_max' hT]
    exact le_setScope (Finset.mem_image_of_mem _ (T.max'_mem hT))

/-- The scope of an indexed family `T : ι → Finset ℕ`, defined as the supremum of
`PaperLib.Combinatorics.setScope (T i)` over `i : ι`. -/
@[expose]
def familyScope {ι : Type*} [Fintype ι] (T : ι → Finset ℕ) : ℕ :=
  Finset.univ.sup fun i ↦ setScope (T i)

/-- Definitional equality for `PaperLib.Combinatorics.familyScope`. -/
theorem familyScope_def {ι : Type*} [Fintype ι] (T : ι → Finset ℕ) :
    familyScope T = Finset.univ.sup fun i ↦ setScope (T i) :=
  rfl

/-- Each constituent set scope `PaperLib.Combinatorics.setScope (T i)` is bounded above by
`PaperLib.Combinatorics.familyScope T`. -/
theorem setScope_le_familyScope {ι : Type*} [Fintype ι] (T : ι → Finset ℕ) (i : ι) :
    setScope (T i) ≤ familyScope T :=
  Finset.le_sup (f := fun j ↦ setScope (T j)) (Finset.mem_univ i)

/-- Upper-bound characterization for `PaperLib.Combinatorics.familyScope T`. -/
theorem familyScope_le_iff {ι : Type*} [Fintype ι] {T : ι → Finset ℕ} {M : ℕ} :
    familyScope T ≤ M ↔ ∀ i, setScope (T i) ≤ M := by
  simp only [familyScope_def, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]

/-- Reindexing a family `T : ι → Finset ℕ` along an equivalence `e : κ ≃ ι` preserves
`PaperLib.Combinatorics.familyScope`. -/
theorem familyScope_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : ι → Finset ℕ) (e : κ ≃ ι) :
    familyScope (fun k ↦ T (e k)) = familyScope T := by
  refine le_antisymm ?_ ?_
  · rw [familyScope_le_iff]
    intro k
    exact setScope_le_familyScope T (e k)
  · rw [familyScope_le_iff]
    intro i
    rw [← e.apply_symm_apply i]
    exact setScope_le_familyScope (fun k ↦ T (e k)) (e.symm i)

/-- Shifting a family `T : ι → Finset ℕ` with at least one nonempty set by `+ 1` increases
`PaperLib.Combinatorics.familyScope` by `1`. -/
theorem familyScope_image_add_one {ι : Type*} [Fintype ι] {T : ι → Finset ℕ}
    (hT : ∃ i, (T i).Nonempty) :
    familyScope (fun i ↦ (T i).image (· + 1)) = familyScope T + 1 := by
  refine le_antisymm ?_ ?_
  · rw [familyScope_le_iff]
    intro i
    rcases (T i).eq_empty_or_nonempty with h_empty | h_ne
    · simp [h_empty]
    · rw [setScope_image_add_one h_ne]
      exact Nat.add_le_add_right (setScope_le_familyScope T i) 1
  · rcases hT with ⟨i₀, hi₀⟩
    obtain ⟨i, _, hi⟩ := Finset.sup_mem_of_nonempty (s := (Finset.univ : Finset ι))
      ⟨i₀, Finset.mem_univ i₀⟩ (f := fun j ↦ setScope (T j))
    dsimp only at hi
    rw [← familyScope_def] at hi
    rcases (T i).eq_empty_or_nonempty with h_empty | h_ne
    · rw [h_empty, setScope_empty] at hi
      rw [← hi, Nat.zero_add]
      have hle : 1 ≤ setScope (T i₀) + 1 := Nat.le_add_left 1 _
      rw [← setScope_image_add_one hi₀] at hle
      exact hle.trans (setScope_le_familyScope (fun j ↦ (T j).image (· + 1)) i₀)
    · rw [← hi, ← setScope_image_add_one h_ne]
      exact setScope_le_familyScope (fun j ↦ (T j).image (· + 1)) i

end Scope

/-! ### 3. Difference Triangle Set Predicates -/

section DTSPredicates

/-- A family `T : ι → Finset ℕ` is a *weak difference triangle set* of block size `w` if every set
`T i` has cardinality `w` and all `w.choose 2` positive differences within each `T i` are
distinct. -/
@[expose]
def IsWeakDTS {ι : Type*} (T : ι → Finset ℕ) (w : ℕ) : Prop :=
  (∀ i, #(T i) = w) ∧ ∀ i, #(posDiffFinset (T i)) = w.choose 2

/-- Definitional equality for `PaperLib.Combinatorics.IsWeakDTS`. -/
theorem isWeakDTS_def {ι : Type*} (T : ι → Finset ℕ) (w : ℕ) :
    IsWeakDTS T w = ((∀ i, #(T i) = w) ∧ ∀ i, #(posDiffFinset (T i)) = w.choose 2) :=
  rfl

/-- Characterization of `PaperLib.Combinatorics.IsWeakDTS`. -/
@[grind =]
theorem isWeakDTS_iff {ι : Type*} {T : ι → Finset ℕ} {w : ℕ} :
    IsWeakDTS T w ↔ (∀ i, #(T i) = w) ∧ ∀ i, #(posDiffFinset (T i)) = w.choose 2 :=
  Iff.rfl

/-- Each block of a weak DTS has cardinality `w`. -/
theorem IsWeakDTS.card_eq {ι : Type*} {T : ι → Finset ℕ} {w : ℕ} (h : IsWeakDTS T w) (i : ι) :
    #(T i) = w :=
  h.1 i

/-- Each block of a weak DTS has `w.choose 2` distinct positive differences. -/
theorem IsWeakDTS.card_posDiffFinset_eq {ι : Type*} {T : ι → Finset ℕ} {w : ℕ}
    (h : IsWeakDTS T w) (i : ι) :
    #(posDiffFinset (T i)) = w.choose 2 :=
  h.2 i

/-- Elementwise distinct-difference characterization of `PaperLib.Combinatorics.IsWeakDTS`. -/
theorem isWeakDTS_iff_injOn_sub {ι : Type*} {T : ι → Finset ℕ} {w : ℕ} :
    IsWeakDTS T w ↔ (∀ i, #(T i) = w) ∧ ∀ i,
      ∀ a₁ ∈ T i, ∀ b₁ ∈ T i, a₁ < b₁ → ∀ a₂ ∈ T i, ∀ b₂ ∈ T i, a₂ < b₂ →
        b₁ - a₁ = b₂ - a₂ → a₁ = a₂ ∧ b₁ = b₂ := by
  rw [isWeakDTS_iff]
  refine and_congr_right fun hcard ↦ forall_congr' fun i ↦ ?_
  rw [← hcard i, card_posDiffFinset_eq_choose_two_iff]

/-- A family `T : ι → Finset ℕ` is a *difference triangle set* (DTS) of block size `w` if it is a
weak DTS and its positive difference finsets `posDiffFinset (T i)` are pairwise disjoint. -/
@[expose]
def IsDTS {ι : Type*} (T : ι → Finset ℕ) (w : ℕ) : Prop :=
  IsWeakDTS T w ∧ Pairwise fun i j ↦ Disjoint (posDiffFinset (T i)) (posDiffFinset (T j))

/-- Definitional equality for `PaperLib.Combinatorics.IsDTS`. -/
theorem isDTS_def {ι : Type*} (T : ι → Finset ℕ) (w : ℕ) :
    IsDTS T w =
      (IsWeakDTS T w ∧ Pairwise fun i j ↦ Disjoint (posDiffFinset (T i)) (posDiffFinset (T j))) :=
  rfl

/-- Characterization of `PaperLib.Combinatorics.IsDTS`. -/
@[grind =]
theorem isDTS_iff {ι : Type*} {T : ι → Finset ℕ} {w : ℕ} :
    IsDTS T w ↔
      IsWeakDTS T w ∧ Pairwise fun i j ↦ Disjoint (posDiffFinset (T i)) (posDiffFinset (T j)) :=
  Iff.rfl

/-- Every DTS is a weak DTS. -/
theorem IsDTS.isWeakDTS {ι : Type*} {T : ι → Finset ℕ} {w : ℕ} (h : IsDTS T w) :
    IsWeakDTS T w :=
  h.1

/-- Distinct blocks of a DTS have disjoint positive difference finsets. -/
theorem IsDTS.pairwise_disjoint {ι : Type*} {T : ι → Finset ℕ} {w : ℕ} (h : IsDTS T w) :
    Pairwise fun i j ↦ Disjoint (posDiffFinset (T i)) (posDiffFinset (T j)) :=
  h.2

/-- A family `T : ι → Finset ℕ` is a *strong difference triangle set* with parameters `(w, M)` if
it is a DTS of block size `w` whose positive differences all belong to `Finset.Icc 1 M`. -/
@[expose]
def IsStrongDTS {ι : Type*} [Fintype ι] (T : ι → Finset ℕ) (w M : ℕ) : Prop :=
  IsDTS T w ∧ Finset.univ.biUnion (fun i ↦ posDiffFinset (T i)) ⊆ Finset.Icc 1 M

/-- Definitional equality for `PaperLib.Combinatorics.IsStrongDTS`. -/
theorem isStrongDTS_def {ι : Type*} [Fintype ι] (T : ι → Finset ℕ) (w M : ℕ) :
    IsStrongDTS T w M =
      (IsDTS T w ∧ Finset.univ.biUnion (fun i ↦ posDiffFinset (T i)) ⊆ Finset.Icc 1 M) :=
  rfl

/-- Characterization of `PaperLib.Combinatorics.IsStrongDTS`. -/
@[grind =]
theorem isStrongDTS_iff {ι : Type*} [Fintype ι] {T : ι → Finset ℕ} {w M : ℕ} :
    IsStrongDTS T w M ↔
      IsDTS T w ∧ Finset.univ.biUnion (fun i ↦ posDiffFinset (T i)) ⊆ Finset.Icc 1 M :=
  Iff.rfl

/-- Every strong DTS is a DTS. -/
theorem IsStrongDTS.isDTS {ι : Type*} [Fintype ι] {T : ι → Finset ℕ} {w M : ℕ}
    (h : IsStrongDTS T w M) : IsDTS T w :=
  h.1

/-- All positive differences of a strong `(w, M)`-DTS lie in `Finset.Icc 1 M`. -/
theorem IsStrongDTS.biUnion_subset {ι : Type*} [Fintype ι] {T : ι → Finset ℕ} {w M : ℕ}
    (h : IsStrongDTS T w M) :
    Finset.univ.biUnion (fun i ↦ posDiffFinset (T i)) ⊆ Finset.Icc 1 M :=
  h.2

/-- A family `T : ι → Finset ℕ` is a *full strong difference triangle set* with parameters `(w, M)`
if it is a DTS of block size `w` whose positive differences partition `Finset.Icc 1 M`. -/
@[expose]
def IsFullStrongDTS {ι : Type*} [Fintype ι] (T : ι → Finset ℕ) (w M : ℕ) : Prop :=
  IsDTS T w ∧ Finset.univ.biUnion (fun i ↦ posDiffFinset (T i)) = Finset.Icc 1 M

/-- Definitional equality for `PaperLib.Combinatorics.IsFullStrongDTS`. -/
theorem isFullStrongDTS_def {ι : Type*} [Fintype ι] (T : ι → Finset ℕ) (w M : ℕ) :
    IsFullStrongDTS T w M =
      (IsDTS T w ∧ Finset.univ.biUnion (fun i ↦ posDiffFinset (T i)) = Finset.Icc 1 M) :=
  rfl

/-- Characterization of `PaperLib.Combinatorics.IsFullStrongDTS`. -/
@[grind =]
theorem isFullStrongDTS_iff {ι : Type*} [Fintype ι] {T : ι → Finset ℕ} {w M : ℕ} :
    IsFullStrongDTS T w M ↔
      IsDTS T w ∧ Finset.univ.biUnion (fun i ↦ posDiffFinset (T i)) = Finset.Icc 1 M :=
  Iff.rfl

/-- Every full strong DTS is a strong DTS. -/
theorem IsFullStrongDTS.isStrongDTS {ι : Type*} [Fintype ι] {T : ι → Finset ℕ} {w M : ℕ}
    (h : IsFullStrongDTS T w M) : IsStrongDTS T w M :=
  ⟨h.1, h.2.subset⟩

/-- Every full strong DTS is a DTS. -/
theorem IsFullStrongDTS.isDTS {ι : Type*} [Fintype ι] {T : ι → Finset ℕ} {w M : ℕ}
    (h : IsFullStrongDTS T w M) : IsDTS T w :=
  h.1

/-- The union of positive difference finsets of a full strong `(w, M)`-DTS equals
`Finset.Icc 1 M`. -/
theorem IsFullStrongDTS.biUnion_eq {ι : Type*} [Fintype ι] {T : ι → Finset ℕ} {w M : ℕ}
    (h : IsFullStrongDTS T w M) :
    Finset.univ.biUnion (fun i ↦ posDiffFinset (T i)) = Finset.Icc 1 M :=
  h.2

end DTSPredicates

/-! ### 4. Invariance, Counting Identity, and Scope Bounds -/

section InvarianceAndBounds

/-- Right translation by `+ k` preserves and reflects `PaperLib.Combinatorics.IsWeakDTS`. -/
theorem isWeakDTS_image_add_right {ι : Type*} (T : ι → Finset ℕ) (w k : ℕ) :
    IsWeakDTS (fun i ↦ (T i).image (· + k)) w ↔ IsWeakDTS T w := by
  simp only [isWeakDTS_iff, posDiffFinset_image_add_right]
  refine and_congr_left fun _ ↦ forall_congr' fun i ↦ ?_
  rw [Finset.card_image_of_injective _ (add_left_injective k)]

/-- Right translation by `+ k` preserves and reflects `PaperLib.Combinatorics.IsDTS`. -/
theorem isDTS_image_add_right {ι : Type*} (T : ι → Finset ℕ) (w k : ℕ) :
    IsDTS (fun i ↦ (T i).image (· + k)) w ↔ IsDTS T w := by
  simp only [isDTS_iff, isWeakDTS_image_add_right, posDiffFinset_image_add_right]

/-- Right translation by `+ k` preserves and reflects `PaperLib.Combinatorics.IsStrongDTS`. -/
theorem isStrongDTS_image_add_right {ι : Type*} [Fintype ι] (T : ι → Finset ℕ) (w M k : ℕ) :
    IsStrongDTS (fun i ↦ (T i).image (· + k)) w M ↔ IsStrongDTS T w M := by
  simp only [isStrongDTS_iff, isDTS_image_add_right, posDiffFinset_image_add_right]

/-- Right translation by `+ k` preserves and reflects
`PaperLib.Combinatorics.IsFullStrongDTS`. -/
theorem isFullStrongDTS_image_add_right {ι : Type*} [Fintype ι] (T : ι → Finset ℕ) (w M k : ℕ) :
    IsFullStrongDTS (fun i ↦ (T i).image (· + k)) w M ↔ IsFullStrongDTS T w M := by
  simp only [isFullStrongDTS_iff, isDTS_image_add_right, posDiffFinset_image_add_right]

/-- Reindexing along `e : κ ≃ ι` preserves and reflects `PaperLib.Combinatorics.IsWeakDTS`. -/
theorem isWeakDTS_comp_equiv {ι κ : Type*} (T : ι → Finset ℕ) (w : ℕ) (e : κ ≃ ι) :
    IsWeakDTS (fun k ↦ T (e k)) w ↔ IsWeakDTS T w := by
  simp only [isWeakDTS_iff, e.forall_congr_left, Equiv.apply_symm_apply]

/-- Reindexing along `e : κ ≃ ι` preserves and reflects `PaperLib.Combinatorics.IsDTS`. -/
theorem isDTS_comp_equiv {ι κ : Type*} (T : ι → Finset ℕ) (w : ℕ) (e : κ ≃ ι) :
    IsDTS (fun k ↦ T (e k)) w ↔ IsDTS T w := by
  simp only [isDTS_iff, isWeakDTS_comp_equiv]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h i j hij
    rw [← e.apply_symm_apply i, ← e.apply_symm_apply j]
    exact h (e.symm.injective.ne hij)
  · intro h k₁ k₂ hk
    exact h (e.injective.ne hk)

private lemma biUnion_posDiffFinset_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : ι → Finset ℕ) (e : κ ≃ ι) :
    Finset.univ.biUnion (fun k ↦ posDiffFinset (T (e k))) =
      Finset.univ.biUnion (fun i ↦ posDiffFinset (T i)) := by
  ext d
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩, fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩⟩

/-- Reindexing along `e : κ ≃ ι` preserves and reflects `PaperLib.Combinatorics.IsStrongDTS`. -/
theorem isStrongDTS_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : ι → Finset ℕ) (w M : ℕ) (e : κ ≃ ι) :
    IsStrongDTS (fun k ↦ T (e k)) w M ↔ IsStrongDTS T w M := by
  simp only [isStrongDTS_iff, isDTS_comp_equiv, biUnion_posDiffFinset_comp_equiv]

/-- Reindexing along `e : κ ≃ ι` preserves and reflects
`PaperLib.Combinatorics.IsFullStrongDTS`. -/
theorem isFullStrongDTS_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : ι → Finset ℕ) (w M : ℕ) (e : κ ≃ ι) :
    IsFullStrongDTS (fun k ↦ T (e k)) w M ↔ IsFullStrongDTS T w M := by
  simp only [isFullStrongDTS_iff, isDTS_comp_equiv, biUnion_posDiffFinset_comp_equiv]

private lemma card_biUnion_posDiffFinset_of_isDTS {ι : Type*} [Fintype ι]
    {T : ι → Finset ℕ} {w : ℕ} (h : IsDTS T w) :
    #(Finset.univ.biUnion fun i ↦ posDiffFinset (T i)) = Fintype.card ι * w.choose 2 := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι))
      fun i ↦ posDiffFinset (T i) :=
    fun i _ j _ hij ↦ h.pairwise_disjoint hij
  rw [Finset.card_biUnion hdisj]
  simp [h.isWeakDTS.card_posDiffFinset_eq]

/-- Packing inequality for strong difference triangle sets: `Fintype.card ι * w.choose 2 ≤ M`. -/
theorem IsStrongDTS.card_mul_choose_two_le {ι : Type*} [Fintype ι]
    {T : ι → Finset ℕ} {w M : ℕ} (h : IsStrongDTS T w M) :
    Fintype.card ι * w.choose 2 ≤ M := by
  have hle := Finset.card_le_card h.biUnion_subset
  rw [card_biUnion_posDiffFinset_of_isDTS h.isDTS, Nat.card_Icc] at hle
  omega

/-- Counting identity for full strong difference triangle sets:
`Fintype.card ι * w.choose 2 = M`. -/
theorem IsFullStrongDTS.card_mul_choose_two_eq {ι : Type*} [Fintype ι]
    {T : ι → Finset ℕ} {w M : ℕ} (h : IsFullStrongDTS T w M) :
    Fintype.card ι * w.choose 2 = M := by
  have hcard := card_biUnion_posDiffFinset_of_isDTS h.isDTS
  rw [h.biUnion_eq, Nat.card_Icc] at hcard
  omega

/-- In the `0`-based convention `T i ⊆ Finset.Iic M`, a strong `(w, M)`-DTS has
`familyScope T ≤ M`. -/
theorem IsStrongDTS.familyScope_le_of_subset_Iic {ι : Type*} [Fintype ι]
    {T : ι → Finset ℕ} {w M : ℕ} (h : IsStrongDTS T w M)
    (hsub : ∀ i, T i ⊆ Finset.Iic M) :
    familyScope T ≤ M := by
  rw [familyScope_le_iff]
  intro i
  rw [setScope_le_iff]
  intro a ha
  by_cases ha0 : a = 0
  · subst ha0
    exact Nat.zero_le M
  · have hpos : 0 < a := Nat.pos_of_ne_zero ha0
    by_cases h0 : 0 ∈ T i
    · have hdiff : a - 0 ∈ Finset.univ.biUnion fun j ↦ posDiffFinset (T j) :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, sub_mem_posDiffFinset h0 ha hpos⟩
      have hicc := Finset.mem_Icc.mp (h.biUnion_subset hdiff)
      omega
    · exact Finset.mem_Iic.mp (hsub i ha)

/-- In the `1`-based convention `T i ⊆ Finset.Icc 1 (M + 1)`, a strong `(w, M)`-DTS has
`familyScope T ≤ M + 1`. -/
theorem IsStrongDTS.familyScope_le_of_subset_Icc_one {ι : Type*} [Fintype ι]
    {T : ι → Finset ℕ} {w M : ℕ} (h : IsStrongDTS T w M)
    (hsub : ∀ i, T i ⊆ Finset.Icc 1 (M + 1)) :
    familyScope T ≤ M + 1 := by
  rw [familyScope_le_iff]
  intro i
  rw [setScope_le_iff]
  intro a ha
  by_cases ha1 : a ≤ 1
  · omega
  · have hgt : 1 < a := Nat.lt_of_not_ge ha1
    by_cases h1 : 1 ∈ T i
    · have hdiff : a - 1 ∈ Finset.univ.biUnion fun j ↦ posDiffFinset (T j) :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, sub_mem_posDiffFinset h1 ha hgt⟩
      have hicc := Finset.mem_Icc.mp (h.biUnion_subset hdiff)
      omega
    · exact (Finset.mem_Icc.mp (hsub i ha)).2

/-- In the `0`-based convention `T i ⊆ Finset.Iic M` with `0 < M`, any full strong `(w, M)`-DTS
contains a block `T i` having both `0 ∈ T i` and `M ∈ T i`. -/
theorem IsFullStrongDTS.zero_mem_and_mem_of_subset_Iic {ι : Type*} [Fintype ι]
    {T : ι → Finset ℕ} {w M : ℕ} (h : IsFullStrongDTS T w M) (hM : 0 < M)
    (hsub : ∀ i, T i ⊆ Finset.Iic M) :
    ∃ i, 0 ∈ T i ∧ M ∈ T i := by
  have hmem : M ∈ Finset.univ.biUnion fun i ↦ posDiffFinset (T i) := by
    rw [h.biUnion_eq]
    exact Finset.mem_Icc.mpr ⟨hM, le_rfl⟩
  rcases Finset.mem_biUnion.mp hmem with ⟨i, _, hi⟩
  rcases mem_posDiffFinset_iff.mp hi with ⟨a, ha, b, hb, hab, hdiff⟩
  have hbM : b ≤ M := Finset.mem_Iic.mp (hsub i hb)
  have ha0 : a = 0 := by omega
  have hbM' : b = M := by omega
  exact ⟨i, ha0 ▸ ha, hbM' ▸ hb⟩

/-- In the `1`-based convention `T i ⊆ Finset.Icc 1 (M + 1)` with `0 < M`, any full strong
`(w, M)`-DTS contains a block `T i` having both `1 ∈ T i` and `M + 1 ∈ T i`. -/
theorem IsFullStrongDTS.one_mem_and_add_one_mem_of_subset_Icc {ι : Type*} [Fintype ι]
    {T : ι → Finset ℕ} {w M : ℕ} (h : IsFullStrongDTS T w M) (hM : 0 < M)
    (hsub : ∀ i, T i ⊆ Finset.Icc 1 (M + 1)) :
    ∃ i, 1 ∈ T i ∧ M + 1 ∈ T i := by
  have hmem : M ∈ Finset.univ.biUnion fun i ↦ posDiffFinset (T i) := by
    rw [h.biUnion_eq]
    exact Finset.mem_Icc.mpr ⟨hM, le_rfl⟩
  rcases Finset.mem_biUnion.mp hmem with ⟨i, _, hi⟩
  rcases mem_posDiffFinset_iff.mp hi with ⟨a, ha, b, hb, hab, hdiff⟩
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hsub i ha)).1
  have hbM : b ≤ M + 1 := (Finset.mem_Icc.mp (hsub i hb)).2
  have ha1' : a = 1 := by omega
  have hbM' : b = M + 1 := by omega
  exact ⟨i, ha1' ▸ ha, hbM' ▸ hb⟩

/-- In the `0`-based convention `T i ⊆ Finset.Iic M` with `0 < M`, any full strong `(w, M)`-DTS
has exact scope `familyScope T = M`. -/
theorem IsFullStrongDTS.familyScope_eq_of_subset_Iic {ι : Type*} [Fintype ι]
    {T : ι → Finset ℕ} {w M : ℕ} (h : IsFullStrongDTS T w M) (hM : 0 < M)
    (hsub : ∀ i, T i ⊆ Finset.Iic M) :
    familyScope T = M := by
  refine le_antisymm (h.isStrongDTS.familyScope_le_of_subset_Iic hsub) ?_
  rcases h.zero_mem_and_mem_of_subset_Iic hM hsub with ⟨i, _, hMi⟩
  exact (le_setScope hMi).trans (setScope_le_familyScope T i)

/-- In the `1`-based convention `T i ⊆ Finset.Icc 1 (M + 1)` with `0 < M`, any full strong
`(w, M)`-DTS has exact scope `familyScope T = M + 1`. -/
theorem IsFullStrongDTS.familyScope_eq_add_one_of_subset_Icc {ι : Type*} [Fintype ι]
    {T : ι → Finset ℕ} {w M : ℕ} (h : IsFullStrongDTS T w M) (hM : 0 < M)
    (hsub : ∀ i, T i ⊆ Finset.Icc 1 (M + 1)) :
    familyScope T = M + 1 := by
  refine le_antisymm (h.isStrongDTS.familyScope_le_of_subset_Icc_one hsub) ?_
  rcases h.one_mem_and_add_one_mem_of_subset_Icc hM hsub with ⟨i, _, hMi⟩
  exact (le_setScope hMi).trans (setScope_le_familyScope T i)

private theorem isFullStrongDTS_zeroBased_witness :
    IsFullStrongDTS (fun _ : Fin 1 ↦ ({0, 1, 3} : Finset ℕ)) 3 3 := by
  have hpd : posDiffFinset ({0, 1, 3} : Finset ℕ) = {1, 2, 3} := by decide
  rw [isFullStrongDTS_iff, isDTS_iff, isWeakDTS_iff]
  refine ⟨⟨⟨fun _ ↦ by decide, fun _ ↦ by rw [hpd]; decide⟩, Subsingleton.pairwise⟩, ?_⟩
  simp_rw [hpd]
  decide

private theorem isFullStrongDTS_oneBased_witness :
    IsFullStrongDTS (fun _ : Fin 1 ↦ ({1, 2, 4} : Finset ℕ)) 3 3 := by
  have himg : (fun _ : Fin 1 ↦ ({1, 2, 4} : Finset ℕ)) =
      fun _ ↦ (({0, 1, 3} : Finset ℕ)).image (· + 1) := by
    ext _ x
    simp
  rw [himg]
  exact (isFullStrongDTS_image_add_right
    (fun _ : Fin 1 ↦ ({0, 1, 3} : Finset ℕ)) 3 3 1).mpr isFullStrongDTS_zeroBased_witness

end InvarianceAndBounds

end PaperLib.Combinatorics
