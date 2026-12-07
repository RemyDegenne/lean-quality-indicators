module

public import PaperLib.Geometry.Metric.LambdaMetric.Products
public import PaperLib.Order.Betweenness.MedianAlgebra.Basic
public import PaperLib.Order.Betweenness.MedianAlgebra.Gate
public import Mathlib.SetTheory.Cardinal.Basic
public import TauCeti.GroupTheory.LambdaTree.Basic
public import TauCeti.GroupTheory.LyndonLength.Basic

import all TauCeti.GroupTheory.LambdaTree.Basic

/-!
# Gromov Hyperbolicity and Median Characterization of `Λ`-Metric Spaces

Foundations of Gromov hyperbolicity, median metric spaces, rank-1 median tree characterization,
and point valence for `Λ`-metric spaces (Chiswell 2001; Bowditch):

1. **Gromov product**: `TauCeti.LambdaMetric.gromovProduct` valued in `DivisibleHull Λ`, together
   with doubling, comparison, symmetry, nonnegativity, and upper-bound lemmas.
2. **Gromov hyperbolicity and basepoint change**: `TauCeti.LambdaMetric.IsGromovHyperbolicWithAt`
   and `TauCeti.LambdaMetric.IsGromovHyperbolicWith`, with Chiswell's basepoint-change inequality
   (`IsGromovHyperbolicWithAt.change_basepoint`, doubling `δ` to `2 • δ`) and the invariance of
   `0`-hyperbolicity under change of basepoint.
3. **Median `Λ`-metric spaces**: `TauCeti.LambdaMetric.IsMedianSpace` (unique metric median for
   every triple), its canonical `MedianAlgebra` structure
   (`IsMedianSpace.median`, `IsMedianSpace.toMedianAlgebra`,
   `IsMedianSpace.dist_eq_add_of_median_eq`), and `TauCeti.LambdaMetric.algebra_to_medianSpace`
   bridging `MedianAlgebra` interval additivity to `IsMedianSpace` and identifying the Gromov
   product with the distance to the median.
4. **Rank-1 median tree characterization**: using `MedianAlgebra.HasFiniteMedianRank`, proving that
   every `Λ`-tree is a `0`-hyperbolic median space with `Λ`-valued Gromov products and median rank
   at most `1` (`IsTree.isMedianSpace`, `IsTree.isGromovHyperbolicWith_zero`,
   `IsTree.exists_coe_eq_gromovProduct`, `IsTree.hasFiniteMedianRank_one`), conversely that a
   geodesic `Λ`-metric space is a `Λ`-tree both when it is `0`-hyperbolic with `Λ`-valued Gromov
   products (`isTree_of_isGeodesic_of_isGromovHyperbolicWith_zero`) and when it carries a metrically
   additive `MedianAlgebra` of median rank at most `1`
   (`isTree_of_isGeodesic_of_medianAlgebra_of_hasFiniteMedianRank_one`), and combining both
   directions into `isTree_iff_isMedianSpace_hasFiniteMedianRank_one`.
5. **Point valence**: `TauCeti.LambdaMetric.IsTree.germRel`, `TauCeti.LambdaMetric.IsTree.valence`,
   and `TauCeti.LambdaMetric.IsTree.HasValence` via the quotient of `{y : X // y ≠ x}` by
   initial-segment germ equivalence.
6. **Domain and counterexample witnesses**: `TauCeti.LambdaMetric.isGromovHyperbolicWith_zero_self`
   and `TauCeti.LambdaMetric.not_isGromovHyperbolicWith_zero_prod_self_int`.

## Main declarations

* `TauCeti.LambdaMetric.gromovProduct`, `TauCeti.LambdaMetric.gromovProduct_def`,
  `TauCeti.LambdaMetric.two_nsmul_gromovProduct`, `TauCeti.LambdaMetric.gromovProduct_comm`,
  `TauCeti.LambdaMetric.gromovProduct_self`, `TauCeti.LambdaMetric.gromovProduct_base_left`,
  `TauCeti.LambdaMetric.gromovProduct_base_right`, `TauCeti.LambdaMetric.gromovProduct_nonneg`,
  `TauCeti.LambdaMetric.gromovProduct_le_left`, `TauCeti.LambdaMetric.gromovProduct_le_right`
* `TauCeti.LambdaMetric.IsGromovHyperbolicWithAt`, `TauCeti.LambdaMetric.IsGromovHyperbolicWith`,
  `TauCeti.LambdaMetric.IsGromovHyperbolicWithAt.change_basepoint`,
  `TauCeti.LambdaMetric.isGromovHyperbolicWith_zero_of_at`,
  `TauCeti.LambdaMetric.isGromovHyperbolicWith_zero_iff_exists`
* `TauCeti.LambdaMetric.IsMedianSpace`, `TauCeti.LambdaMetric.IsMedianSpace.median`,
  `TauCeti.LambdaMetric.IsMedianSpace.toMedianAlgebra`,
  `TauCeti.LambdaMetric.IsMedianSpace.dist_eq_add_of_median_eq`,
  `TauCeti.LambdaMetric.algebra_to_medianSpace`
* `TauCeti.LambdaMetric.IsTree.isMedianSpace`,
  `TauCeti.LambdaMetric.IsTree.isGromovHyperbolicWith_zero`,
  `TauCeti.LambdaMetric.IsTree.exists_coe_eq_gromovProduct`,
  `TauCeti.LambdaMetric.hasFiniteMedianRank_one_of_isGromovHyperbolicWith_zero`,
  `TauCeti.LambdaMetric.IsTree.hasFiniteMedianRank_one`,
  `TauCeti.LambdaMetric.isTree_of_isGeodesic_of_isGromovHyperbolicWith_zero`,
  `TauCeti.LambdaMetric.isTree_of_isGeodesic_of_medianAlgebra_of_hasFiniteMedianRank_one`,
  `TauCeti.LambdaMetric.isTree_iff_isMedianSpace_hasFiniteMedianRank_one`
* `TauCeti.LambdaMetric.IsTree.germRel`, `TauCeti.LambdaMetric.IsTree.germSetoid`,
  `TauCeti.LambdaMetric.IsTree.valence`, `TauCeti.LambdaMetric.IsTree.HasValence`
* `TauCeti.LambdaMetric.isGromovHyperbolicWith_zero_self`,
  `TauCeti.LambdaMetric.not_isGromovHyperbolicWith_zero_prod_self_int`
-/

public section

open Set

namespace TauCeti.LambdaMetric

open PaperLib

section GromovProduct

variable {Λ X : Type*} [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]
  (d : LambdaMetric Λ X)

/-- The Gromov product `(x | y)_p = (d x p + d y p - d x y) / 2` of `x` and `y` at basepoint
`p` in a `Λ`-metric space, valued in `DivisibleHull Λ`. -/
@[expose]
def gromovProduct (p x y : X) : DivisibleHull Λ :=
  DivisibleHull.mk (d x p + d y p - d x y) 2

/-- Definitional expansion of `TauCeti.LambdaMetric.gromovProduct`. -/
theorem gromovProduct_def (p x y : X) :
    d.gromovProduct p x y = DivisibleHull.mk (d x p + d y p - d x y) 2 :=
  rfl

/-- Twice the Gromov product equals the canonical image of `d x p + d y p - d x y` in
`DivisibleHull Λ`. -/
theorem two_nsmul_gromovProduct (p x y : X) :
    2 • d.gromovProduct p x y = ((d x p + d y p - d x y : Λ) : DivisibleHull Λ) := by
  simp only [gromovProduct, DivisibleHull.nsmul_mk, DivisibleHull.mk_eq_mk_iff_smul_eq_smul]
  simp

/-- Gromov products compare via their numerators in `Λ`. -/
theorem gromovProduct_le_gromovProduct_iff {p x y p' x' y' : X} :
    d.gromovProduct p x y ≤ d.gromovProduct p' x' y' ↔
      d x p + d y p - d x y ≤ d x' p' + d y' p' - d x' y' := by
  simp [gromovProduct]

/-- Strict comparison of Gromov products via their numerators in `Λ`. -/
theorem gromovProduct_lt_gromovProduct_iff {p x y p' x' y' : X} :
    d.gromovProduct p x y < d.gromovProduct p' x' y' ↔
      d x p + d y p - d x y < d x' p' + d y' p' - d x' y' := by
  simp only [lt_iff_le_not_ge, gromovProduct_le_gromovProduct_iff]

/-- Equality of Gromov products via their numerators in `Λ`. -/
theorem gromovProduct_eq_gromovProduct_iff {p x y p' x' y' : X} :
    d.gromovProduct p x y = d.gromovProduct p' x' y' ↔
      d x p + d y p - d x y = d x' p' + d y' p' - d x' y' := by
  simp only [le_antisymm_iff, gromovProduct_le_gromovProduct_iff]

/-- An element `c : Λ` embeds onto `d.gromovProduct p x y` if and only if
`2 • c = d x p + d y p - d x y`. -/
theorem coe_eq_gromovProduct_iff {c : Λ} {p x y : X} :
    (c : DivisibleHull Λ) = d.gromovProduct p x y ↔ 2 • c = d x p + d y p - d x y := by
  simp [gromovProduct, DivisibleHull.mk_eq_mk_iff_smul_eq_smul]

/-- An element `c : Λ` is at most `d.gromovProduct p x y` if and only if
`2 • c ≤ d x p + d y p - d x y`. -/
theorem coe_le_gromovProduct_iff {c : Λ} {p x y : X} :
    (c : DivisibleHull Λ) ≤ d.gromovProduct p x y ↔ 2 • c ≤ d x p + d y p - d x y := by
  simp [gromovProduct]

/-- `d.gromovProduct p x y` is at most `(c : DivisibleHull Λ)` if and only if
`d x p + d y p - d x y ≤ 2 • c`. -/
theorem gromovProduct_le_coe_iff {c : Λ} {p x y : X} :
    d.gromovProduct p x y ≤ (c : DivisibleHull Λ) ↔ d x p + d y p - d x y ≤ 2 • c := by
  simp [gromovProduct]

/-- Symmetry of the Gromov product in its two arguments. -/
theorem gromovProduct_comm (p x y : X) : d.gromovProduct p x y = d.gromovProduct p y x := by
  rw [gromovProduct_eq_gromovProduct_iff, add_comm (d x p), d.symm x y]

/-- The Gromov product of `x` with itself at basepoint `p` equals `d x p`. -/
@[simp]
theorem gromovProduct_self (p x : X) : d.gromovProduct p x x = (d x p : DivisibleHull Λ) := by
  rw [eq_comm, coe_eq_gromovProduct_iff]
  simp [two_nsmul]

/-- The Gromov product vanishes when the first argument equals the basepoint. -/
@[simp]
theorem gromovProduct_base_left (p y : X) : d.gromovProduct p p y = 0 := by
  simp [gromovProduct, d.symm y p]

/-- The Gromov product vanishes when the second argument equals the basepoint. -/
@[simp]
theorem gromovProduct_base_right (p x : X) : d.gromovProduct p x p = 0 := by
  rw [gromovProduct_comm]
  exact d.gromovProduct_base_left p x

/-- The Gromov product is always nonnegative, by the triangle inequality. -/
theorem gromovProduct_nonneg (p x y : X) : 0 ≤ d.gromovProduct p x y := by
  rw [← DivisibleHull.mk_zero 1]
  refine (d.coe_le_gromovProduct_iff (c := 0)).2 ?_
  have htri := d.triangle x p y
  rw [d.symm p y] at htri
  simpa [sub_nonneg] using htri

/-- The Gromov product `d.gromovProduct p x y` is bounded above by `d x p`. -/
theorem gromovProduct_le_left (p x y : X) : d.gromovProduct p x y ≤ (d x p : DivisibleHull Λ) := by
  rw [gromovProduct_le_coe_iff, two_nsmul, sub_le_iff_le_add, add_assoc, add_le_add_iff_left]
  have htri := d.triangle y x p
  rw [d.symm y x, add_comm] at htri
  exact htri

/-- The Gromov product `d.gromovProduct p x y` is bounded above by `d y p`. -/
theorem gromovProduct_le_right (p x y : X) : d.gromovProduct p x y ≤ (d y p : DivisibleHull Λ) := by
  rw [gromovProduct_comm]
  exact d.gromovProduct_le_left p y x

end GromovProduct

/-! ### Gromov Hyperbolicity and Basepoint Change -/

section GromovHyperbolicity

variable {Λ X : Type*} [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]
  (d : LambdaMetric Λ X)

/-- `d` is `δ`-Gromov hyperbolic at basepoint `p` (`IsGromovHyperbolicWithAt δ p`) if
`min (d.gromovProduct p x z) (d.gromovProduct p y z) ≤ d.gromovProduct p x y + δ` for all
`x y z : X`. -/
@[expose]
def IsGromovHyperbolicWithAt (δ : DivisibleHull Λ) (p : X) : Prop :=
  ∀ x y z : X, min (d.gromovProduct p x z) (d.gromovProduct p y z) ≤ d.gromovProduct p x y + δ

/-- Definitional expansion of `TauCeti.LambdaMetric.IsGromovHyperbolicWithAt`. -/
theorem isGromovHyperbolicWithAt_def (δ : DivisibleHull Λ) (p : X) :
    d.IsGromovHyperbolicWithAt δ p =
      (∀ x y z : X, min (d.gromovProduct p x z) (d.gromovProduct p y z) ≤
        d.gromovProduct p x y + δ) :=
  rfl

/-- Characterization of `TauCeti.LambdaMetric.IsGromovHyperbolicWithAt`. -/
@[simp, grind =]
theorem isGromovHyperbolicWithAt_iff {δ : DivisibleHull Λ} {p : X} :
    d.IsGromovHyperbolicWithAt δ p ↔
      ∀ x y z : X, min (d.gromovProduct p x z) (d.gromovProduct p y z) ≤
        d.gromovProduct p x y + δ :=
  Iff.rfl

/-- `d` is `δ`-Gromov hyperbolic (`IsGromovHyperbolicWith δ`) if it is `δ`-Gromov hyperbolic at
every basepoint `p : X`. -/
@[expose]
def IsGromovHyperbolicWith (δ : DivisibleHull Λ) : Prop :=
  ∀ p : X, d.IsGromovHyperbolicWithAt δ p

/-- Definitional expansion of `TauCeti.LambdaMetric.IsGromovHyperbolicWith`. -/
theorem isGromovHyperbolicWith_def (δ : DivisibleHull Λ) :
    d.IsGromovHyperbolicWith δ = (∀ p : X, d.IsGromovHyperbolicWithAt δ p) :=
  rfl

/-- Characterization of `TauCeti.LambdaMetric.IsGromovHyperbolicWith`. -/
@[simp, grind =]
theorem isGromovHyperbolicWith_iff {δ : DivisibleHull Λ} :
    d.IsGromovHyperbolicWith δ ↔ ∀ p : X, d.IsGromovHyperbolicWithAt δ p :=
  Iff.rfl

private lemma nsmul_two_injective_hull : Function.Injective (fun a : DivisibleHull Λ ↦ 2 • a) :=
  nsmul_right_injective (by norm_num : 2 ≠ 0)

/-- **Basepoint change lemma** (Chiswell Lemma 1.2.5): if `d` is `δ`-Gromov hyperbolic at `p₁`,
then `d` is `(2 • δ)`-Gromov hyperbolic at any basepoint `p₂`. -/
theorem IsGromovHyperbolicWithAt.change_basepoint {d : LambdaMetric Λ X} {δ : DivisibleHull Λ}
    {p₁ : X} (h : d.IsGromovHyperbolicWithAt δ p₁) (p₂ : X) :
    d.IsGromovHyperbolicWithAt (2 • δ) p₂ := by
  let u : X → DivisibleHull Λ := fun w ↦ DivisibleHull.mk (d w p₂ - d w p₁) 2
  let c₀ : DivisibleHull Λ := DivisibleHull.mk (d p₂ p₁) 2
  have hu_two (w : X) : 2 • u w = ((d w p₂ - d w p₁ : Λ) : DivisibleHull Λ) := by
    simp only [u, DivisibleHull.nsmul_mk, DivisibleHull.mk_eq_mk_iff_smul_eq_smul]; simp
  have hc₀_two : 2 • c₀ = ((d p₂ p₁ : Λ) : DivisibleHull Λ) := by
    simp only [c₀, DivisibleHull.nsmul_mk, DivisibleHull.mk_eq_mk_iff_smul_eq_smul]; simp
  have hgp_shift (a b : X) :
      d.gromovProduct p₂ a b = d.gromovProduct p₁ a b + u a + u b := by
    apply nsmul_two_injective_hull (Λ := Λ)
    dsimp only
    rw [nsmul_add, nsmul_add, d.two_nsmul_gromovProduct, d.two_nsmul_gromovProduct,
      hu_two a, hu_two b, ← DivisibleHull.coe_add, ← DivisibleHull.coe_add]
    congr 1; abel
  have hgp_p₂ (w : X) : d.gromovProduct p₁ w p₂ + u w = c₀ := by
    apply nsmul_two_injective_hull (Λ := Λ)
    dsimp only
    rw [nsmul_add, d.two_nsmul_gromovProduct, hu_two w, hc₀_two, ← DivisibleHull.coe_add]
    congr 1; abel
  have hgp_anti {a b : X} (hab : u a ≤ u b) :
      d.gromovProduct p₁ b p₂ ≤ d.gromovProduct p₁ a p₂ :=
    le_of_add_le_add_right
      (((hgp_p₂ b).trans (hgp_p₂ a).symm) ▸ add_le_add_right hab (d.gromovProduct p₁ b p₂))
  have huz_of_gp {a b : X} (hle : d.gromovProduct p₁ a p₂ ≤ d.gromovProduct p₁ b p₂ + δ) :
      u b ≤ u a + δ := by
    have hsum := add_le_add_left hle (u a + u b)
    have hlhs : d.gromovProduct p₁ a p₂ + (u a + u b) = c₀ + u b := by rw [← add_assoc, hgp_p₂ a]
    have hrhs : d.gromovProduct p₁ b p₂ + δ + (u a + u b) = c₀ + u a + δ := by
      calc d.gromovProduct p₁ b p₂ + δ + (u a + u b)
          = (d.gromovProduct p₁ b p₂ + u b) + u a + δ := by abel
        _ = c₀ + u a + δ := by rw [hgp_p₂ b]
    rw [hlhs, hrhs] at hsum
    exact le_of_add_le_add_left (a := c₀) (by simpa [add_assoc] using hsum)
  have hchain {a b c : X} (h3' : d.gromovProduct p₁ a c ≤ d.gromovProduct p₁ c p₂ + δ)
      (h2 : d.gromovProduct p₁ b p₂ ≤ d.gromovProduct p₁ a b + δ) :
      d.gromovProduct p₁ a c + u a + u c ≤ d.gromovProduct p₁ a b + u a + u b + (δ + δ) := by
    have hs1 : d.gromovProduct p₁ a c + u c ≤ c₀ + δ := by
      have := add_le_add_left h3' (u c); rwa [add_right_comm, hgp_p₂ c] at this
    have hs2 : c₀ ≤ d.gromovProduct p₁ a b + u b + δ := by
      have := add_le_add_left h2 (u b); rwa [hgp_p₂ b, add_right_comm] at this
    calc d.gromovProduct p₁ a c + u a + u c = d.gromovProduct p₁ a c + u c + u a :=
          add_right_comm ..
      _ ≤ (d.gromovProduct p₁ a b + u b + δ + δ) + u a :=
          add_le_add_left (hs1.trans (add_le_add_left hs2 δ)) (u a)
      _ = d.gromovProduct p₁ a b + u a + u b + (δ + δ) := by abel
  have h_symmetric (x y z : X) (hxz_yz : d.gromovProduct p₁ x z ≤ d.gromovProduct p₁ y z) :
      min (d.gromovProduct p₂ x z) (d.gromovProduct p₂ y z) ≤ d.gromovProduct p₂ x y + 2 • δ := by
    have h1 : d.gromovProduct p₁ x z ≤ d.gromovProduct p₁ x y + δ :=
      (min_eq_left hxz_yz) ▸ h x y z
    rw [hgp_shift x z, hgp_shift y z, hgp_shift x y, two_nsmul]
    rcases le_total (u x) (u y) with huxy | huyx
    · have hpxy := hgp_anti huxy
      have h2 : d.gromovProduct p₁ y p₂ ≤ d.gromovProduct p₁ x y + δ :=
        (min_eq_right hpxy) ▸ h x y p₂
      have h3 := h z p₂ x
      rw [d.gromovProduct_comm p₁ z x, d.gromovProduct_comm p₁ p₂ x] at h3
      refine (min_le_left _ _).trans ?_
      rcases le_total (d.gromovProduct p₁ x z) (d.gromovProduct p₁ x p₂) with hcase | hcase
      · exact hchain ((min_eq_left hcase) ▸ h3) h2
      · have huz_uy := huz_of_gp (hpxy.trans ((min_eq_right hcase) ▸ h3))
        calc d.gromovProduct p₁ x z + u x + u z
            ≤ (d.gromovProduct p₁ x y + δ) + u x + (u y + δ) :=
              add_le_add (add_le_add_left h1 (u x)) huz_uy
          _ = d.gromovProduct p₁ x y + u x + u y + (δ + δ) := by abel
    · have h2 : d.gromovProduct p₁ x p₂ ≤ d.gromovProduct p₁ x y + δ :=
        (min_eq_left (hgp_anti huyx)) ▸ h x y p₂
      have h3 := h z p₂ y
      rw [d.gromovProduct_comm p₁ z y, d.gromovProduct_comm p₁ p₂ y] at h3
      rcases le_total (d.gromovProduct p₁ y z) (d.gromovProduct p₁ y p₂) with hcase | hcase
      · refine (min_le_right _ _).trans ?_
        have h2' : d.gromovProduct p₁ x p₂ ≤ d.gromovProduct p₁ y x + δ := by
          rwa [d.gromovProduct_comm p₁ y x]
        have hc := hchain ((min_eq_left hcase) ▸ h3) h2'
        rw [d.gromovProduct_comm p₁ y x] at hc
        calc d.gromovProduct p₁ y z + u y + u z
            ≤ d.gromovProduct p₁ x y + u y + u x + (δ + δ) := hc
          _ = d.gromovProduct p₁ x y + u x + u y + (δ + δ) := by abel
      · refine (min_le_left _ _).trans ?_
        have huz_uy := huz_of_gp ((min_eq_right hcase) ▸ h3)
        calc d.gromovProduct p₁ x z + u x + u z
            ≤ (d.gromovProduct p₁ x y + δ) + u x + (u y + δ) :=
              add_le_add (add_le_add_left h1 (u x)) huz_uy
          _ = d.gromovProduct p₁ x y + u x + u y + (δ + δ) := by abel
  intro x y z
  rcases le_total (d.gromovProduct p₁ x z) (d.gromovProduct p₁ y z) with hxz | hyz
  · exact h_symmetric x y z hxz
  · rw [min_comm, d.gromovProduct_comm p₂ x y]
    exact h_symmetric y x z hyz

/-- If `d` is `0`-Gromov hyperbolic at a single basepoint `p`, then `d` is `0`-Gromov hyperbolic
at every basepoint. -/
theorem isGromovHyperbolicWith_zero_of_at {d : LambdaMetric Λ X} {p : X}
    (h : d.IsGromovHyperbolicWithAt 0 p) : d.IsGromovHyperbolicWith 0 := by
  intro q
  simpa only [nsmul_zero] using h.change_basepoint q

/-- On a nonempty `Λ`-metric space, `0`-Gromov hyperbolicity holds globally if and only if it
holds at some basepoint. -/
theorem isGromovHyperbolicWith_zero_iff_exists [Nonempty X] :
    d.IsGromovHyperbolicWith 0 ↔ ∃ p : X, d.IsGromovHyperbolicWithAt 0 p :=
  ⟨fun h ↦ let ⟨p⟩ := ‹Nonempty X›; ⟨p, h p⟩, fun ⟨_, hp⟩ ↦ isGromovHyperbolicWith_zero_of_at hp⟩

end GromovHyperbolicity

private lemma eq_zero_of_two_nsmul_eq_zero {Λ : Type*} [AddCommGroup Λ] [LinearOrder Λ]
    [IsOrderedAddMonoid Λ] {a : Λ} (h2 : 2 • a = 0) (ha : 0 ≤ a) : a = 0 := by
  rw [two_nsmul] at h2
  by_contra hne
  exact absurd h2 (ne_of_gt (add_pos (lt_of_le_of_ne ha (Ne.symm hne))
    (lt_of_le_of_ne ha (Ne.symm hne))))

private lemma eq_zero_of_add_le_right {Λ : Type*} [AddCommGroup Λ] [LinearOrder Λ]
    [IsOrderedAddMonoid Λ] {a b : Λ} (hle : a + b ≤ b) (ha : 0 ≤ a) : a = 0 :=
  le_antisymm (le_of_add_le_add_right (a := b) (by simpa using hle)) ha

private lemma between_symm {Λ X : Type*} [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]
    {d : LambdaMetric Λ X} {a b c : X} (h : d a b = d a c + d c b) :
    d b a = d b c + d c a := by
  rw [d.symm b a, d.symm b c, d.symm c a, add_comm, h]

private lemma between_trans {Λ X : Type*} [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]
    {d : LambdaMetric Λ X} {a b c w : X}
    (hab : d a b = d a c + d c b) (hac : d a c = d a w + d w c) :
    d a b = d a w + d w b ∧ d w b = d w c + d c b := by
  have hle : d a w + d w b ≤ d a b := by
    calc d a w + d w b ≤ d a w + (d w c + d c b) := add_le_add_right (d.triangle w c b) _
      _ = (d a w + d w c) + d c b := (add_assoc ..).symm
      _ = d a b := by rw [← hac, ← hab]
  have hawb : d a b = d a w + d w b := le_antisymm (d.triangle a w b) hle
  refine ⟨hawb, add_left_cancel (a := d a w) ?_⟩
  rw [← hawb, hab, hac, add_assoc]

/-! ### Median `Λ`-Metric Spaces -/

section MedianMetric

variable {Λ X : Type*} [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]
  (d : LambdaMetric Λ X)

/-- A `Λ`-metric space is a **median space** (`IsMedianSpace d`) if every triple of points
`x y z : X` admits a unique metric median `m : X` lying simultaneously between `(x, y)`,
`(y, z)`, and `(x, z)`. -/
@[expose]
def IsMedianSpace : Prop :=
  ∀ x y z : X, ∃! m : X,
    d x y = d x m + d m y ∧ d y z = d y m + d m z ∧ d x z = d x m + d m z

/-- Definitional expansion of `TauCeti.LambdaMetric.IsMedianSpace`. -/
theorem isMedianSpace_def :
    d.IsMedianSpace = (∀ x y z : X, ∃! m : X,
      d x y = d x m + d m y ∧ d y z = d y m + d m z ∧ d x z = d x m + d m z) :=
  rfl

/-- Characterization of `TauCeti.LambdaMetric.IsMedianSpace`. -/
@[simp, grind =]
theorem isMedianSpace_iff :
    d.IsMedianSpace ↔ ∀ x y z : X, ∃! m : X,
      d x y = d x m + d m y ∧ d y z = d y m + d m z ∧ d x z = d x m + d m z :=
  Iff.rfl

/-- The unique metric median of a triple `(x, y, z)` in a median `Λ`-metric space. -/
@[expose]
noncomputable def IsMedianSpace.median {d : LambdaMetric Λ X} (hm : d.IsMedianSpace)
    (x y z : X) : X :=
  (hm x y z).choose

/-- Definitional expansion of `TauCeti.LambdaMetric.IsMedianSpace.median`. -/
theorem IsMedianSpace.median_def {d : LambdaMetric Λ X} (hm : d.IsMedianSpace) (x y z : X) :
    hm.median x y z = (hm x y z).choose :=
  rfl

/-- The metric median `hm.median x y z` lies simultaneously between `(x, y)`, `(y, z)`, and
`(x, z)`. -/
theorem IsMedianSpace.median_spec {d : LambdaMetric Λ X} (hm : d.IsMedianSpace) (x y z : X) :
    d x y = d x (hm.median x y z) + d (hm.median x y z) y ∧
    d y z = d y (hm.median x y z) + d (hm.median x y z) z ∧
    d x z = d x (hm.median x y z) + d (hm.median x y z) z :=
  (hm x y z).choose_spec.1

/-- Uniqueness of the metric median: any point lying between `(x, y)`, `(y, z)`, and `(x, z)`
equals `hm.median x y z`. -/
theorem IsMedianSpace.eq_median_of_between {d : LambdaMetric Λ X} (hm : d.IsMedianSpace)
    {x y z w : X} (hxy : d x y = d x w + d w y) (hyz : d y z = d y w + d w z)
    (hxz : d x z = d x w + d w z) : w = hm.median x y z :=
  (hm x y z).choose_spec.2 w ⟨hxy, hyz, hxz⟩

/-- Distance additivity along the first two arguments through `hm.median x y z`. -/
theorem IsMedianSpace.median_dist_left_mid {d : LambdaMetric Λ X} (hm : d.IsMedianSpace)
    (x y z : X) : d x y = d x (hm.median x y z) + d (hm.median x y z) y :=
  (hm.median_spec x y z).1

/-- Metric interval additivity for `hm.median`: `hm.median a b c = c` implies
`d a b = d a c + d c b`. -/
theorem IsMedianSpace.dist_eq_add_of_median_eq {d : LambdaMetric Λ X} (hm : d.IsMedianSpace)
    {a b c : X} (h : hm.median a b c = c) : d a b = d a c + d c b :=
  h ▸ hm.median_dist_left_mid a b c

/-- Characterization of `hm.median a b c = c` by metric betweenness `d a b = d a c + d c b`. -/
theorem IsMedianSpace.median_eq_right_iff {d : LambdaMetric Λ X} (hm : d.IsMedianSpace)
    {a b c : X} : hm.median a b c = c ↔ d a b = d a c + d c b :=
  ⟨hm.dist_eq_add_of_median_eq, fun h ↦
    (hm.eq_median_of_between h (by rw [d.refl, add_zero]) (by rw [d.refl, add_zero])).symm⟩

private lemma IsMedianSpace.median_comm_right {d : LambdaMetric Λ X} (hm : d.IsMedianSpace)
    (x y z : X) : hm.median x y z = hm.median x z y := by
  obtain ⟨h1, h2, h3⟩ := hm.median_spec x y z
  exact hm.eq_median_of_between h3 (between_symm h2) h1

private lemma IsMedianSpace.median_comm_left {d : LambdaMetric Λ X} (hm : d.IsMedianSpace)
    (x y z : X) : hm.median x y z = hm.median y x z := by
  obtain ⟨h1, h2, h3⟩ := hm.median_spec x y z
  exact hm.eq_median_of_between (between_symm h1) h3 h2

private lemma IsMedianSpace.median_self_left {d : LambdaMetric Λ X} (hm : d.IsMedianSpace)
    (x y : X) : hm.median x x y = x :=
  (hm.eq_median_of_between (by rw [d.refl, zero_add]) (by rw [d.refl, zero_add])
    (by rw [d.refl, zero_add])).symm

private lemma IsMedianSpace.median_assoc_aux {d : LambdaMetric Λ X} (hm : d.IsMedianSpace)
    (x y w z : X) :
    hm.median (hm.median x y z) w z = hm.median (hm.median x y z) (hm.median y w z) z := by
  set p := hm.median x y z
  set q := hm.median y w z
  set r := hm.median p w z
  set t := hm.median y w r
  have hzpy : d z y = d z p + d p y := between_symm (hm.median_spec x y z).2.1
  have hzrp : d z p = d z r + d r p := between_symm (hm.median_spec p w z).2.2
  have hzrw : d z w = d z r + d r w := between_symm (hm.median_spec p w z).2.1
  have hzry : d z y = d z r + d r y := (between_trans hzpy hzrp).1
  have h1 := between_trans (between_symm hzry) (hm.median_spec y w r).2.2
  have h2 := between_trans (between_symm hzrw) (hm.median_spec y w r).2.1
  have htq : t = q := hm.eq_median_of_between (hm.median_spec y w r).1 h2.1 h1.1
  have hwrq : d w r = d w q + d q r := htq ▸ (hm.median_spec y w r).2.1
  have h3 := between_trans (between_symm (hm.median_spec p w z).1) hwrq
  exact hm.eq_median_of_between (between_symm h3.2) (htq ▸ h1.2) (hm.median_spec p w z).2.2

private lemma IsMedianSpace.median_assoc {d : LambdaMetric Λ X} (hm : d.IsMedianSpace)
    (x y w z : X) : hm.median (hm.median x y z) w z = hm.median x (hm.median y w z) z := by
  have h1 := hm.median_assoc_aux x y w z
  have h2 := hm.median_assoc_aux w y x z
  rw [hm.median_comm_left (hm.median w y z) x z, hm.median_comm_left w y z,
    hm.median_comm_left (hm.median y w z) (hm.median y x z) z, hm.median_comm_left y x z] at h2
  exact h1.trans h2.symm

private lemma IsMedianSpace.between_of_median_eq_median {d : LambdaMetric Λ X}
    (hm : d.IsMedianSpace) {a p s w : X}
    (hpsw : d p w = d p s + d s w) (heq : hm.median a p s = hm.median a p w) :
    d a w = d a s + d s w := by
  set r := hm.median a p w
  obtain ⟨_, hpw, haw⟩ := hm.median_spec a p w
  obtain ⟨_, hps, has⟩ := hm.median_spec a p s
  rw [heq] at hps has
  have hrw : d r w = d r s + d s w := add_left_cancel (by
    rw [← hpw, hpsw, hps, add_assoc])
  rw [haw, hrw, ← add_assoc, ← has]

private lemma IsMedianSpace.gate_between {d : LambdaMetric Λ X} (hm : d.IsMedianSpace)
    {x u v t : X} (ht : d u v = d u t + d t v) :
    d x t = d x (hm.median x u v) + d (hm.median x u v) t := by
  have hmt : hm.median u v t = t := hm.median_eq_right_iff.mpr ht
  have heq : hm.median t u (hm.median x u v) = hm.median t u x := by
    calc hm.median t u (hm.median x u v)
        = hm.median (hm.median x v u) t u := by
          rw [hm.median_comm_right x u v, hm.median_comm_right t u, hm.median_comm_left t]
      _ = hm.median x (hm.median v t u) u := hm.median_assoc x v t u
      _ = hm.median x t u := by rw [hm.median_comm_right v t u, hm.median_comm_left v u t, hmt]
      _ = hm.median t u x := by rw [hm.median_comm_left x t u, hm.median_comm_right t x u]
  exact between_symm (hm.between_of_median_eq_median
    (between_symm (hm.median_spec x u v).1) heq)

private lemma IsMedianSpace.interval_convex {d : LambdaMetric Λ X} (hm : d.IsMedianSpace)
    {u v b c w : X} (hb : hm.median u v b = b) (hc : hm.median u v c = c)
    (hw : hm.median b c w = w) : hm.median u v w = w := by
  have hrot (a₁ a₂ a₃ : X) : hm.median a₁ a₂ a₃ = hm.median a₂ a₃ a₁ := by
    rw [hm.median_comm_left, hm.median_comm_right]
  have houter (a₁ a₂ a₃ : X) : hm.median a₁ a₂ a₃ = hm.median a₃ a₂ a₁ := by
    rw [hm.median_comm_left, hm.median_comm_right, hm.median_comm_left]
  have hself_r (a₁ a₂ : X) : hm.median a₁ a₂ a₂ = a₂ := by
    rw [hrot, hm.median_self_left]
  set p := hm.median b c u
  set q := hm.median b c v
  have hpuv : hm.median p v u = p := by
    rw [hm.median_assoc b c v u, houter c v u, hc]
  have hpvb : hm.median p v b = b := by
    change hm.median (hm.median b c u) v b = b
    rw [hrot b c u, hm.median_assoc c u v b, hb, hself_r]
  have hpvc : hm.median p v c = c := by
    change hm.median (hm.median b c u) v c = c
    rw [hm.median_comm_right b c u, hm.median_assoc b u v c, hc, hself_r]
  have hqpv : hm.median q p v = q := by
    rw [hm.median_assoc b c p v, hrot c p v, hpvc]
  have hpqb : hm.median p q b = b := by
    rw [hm.median_comm_left p q b]
    change hm.median (hm.median b c v) p b = b
    rw [hrot b c v, hm.median_assoc c v p b, hm.median_comm_left v p b, hpvb, hself_r]
  have hpqc : hm.median p q c = c := by
    rw [hm.median_comm_left p q c]
    change hm.median (hm.median b c v) p c = c
    rw [hm.median_comm_right b c v, hm.median_assoc b v p c, hm.median_comm_left v p c,
      hpvc, hself_r]
  set s := hm.median p q w
  have hbs : hm.median b p s = hm.median b p w := by
    calc hm.median b p s = hm.median (hm.median w q p) b p := by
          rw [hrot b p s, hrot p s b]; dsimp only [s]; rw [houter p q w]
      _ = hm.median w (hm.median q b p) p := hm.median_assoc w q b p
      _ = hm.median w b p := by rw [hm.median_comm_left q b p, houter b q p, hpqb]
      _ = hm.median b p w := hrot w b p
  have hcs : hm.median c p s = hm.median c p w := by
    calc hm.median c p s = hm.median (hm.median w q p) c p := by
          rw [hrot c p s, hrot p s c]; dsimp only [s]; rw [houter p q w]
      _ = hm.median w (hm.median q c p) p := hm.median_assoc w q c p
      _ = hm.median w c p := by rw [hm.median_comm_left q c p, houter c q p, hpqc]
      _ = hm.median c p w := hrot w c p
  have hbw := hm.between_of_median_eq_median (hm.median_spec p q w).2.2 hbs
  have hcw := hm.between_of_median_eq_median (hm.median_spec p q w).2.2 hcs
  have hbc : d b c = d b w + d w c := hm.dist_eq_add_of_median_eq hw
  have hle : 2 • d s w + d b c ≤ d b c := by
    calc 2 • d s w + d b c ≤ (d s w + d s w) + (d b s + d s c) := by
          rw [two_nsmul]; exact add_le_add_right (d.triangle b s c) _
      _ = (d b s + d s w) + (d c s + d s w) := by rw [d.symm s c]; abel
      _ = d b w + d w c := by rw [← hbw, ← hcw, d.symm c w]
      _ = d b c := hbc.symm
  have hsw : hm.median p q w = w := d.eq_zero_iff.mp (eq_zero_of_two_nsmul_eq_zero
    (eq_zero_of_add_le_right hle
      (by rw [two_nsmul]; exact add_nonneg (d.nonneg s w) (d.nonneg s w)))
    (d.nonneg s w))
  have hpvw : hm.median p v w = w := by
    calc hm.median p v w = hm.median w v p := houter p v w
      _ = hm.median (hm.median w q p) v p := by rw [houter w q p, hsw]
      _ = hm.median w (hm.median q v p) p := hm.median_assoc w q v p
      _ = hm.median w q p := by rw [hm.median_comm_right q v p, hqpv]
      _ = w := by rw [houter w q p, hsw]
  calc hm.median u v w = hm.median w u v := by rw [hrot u v w, hrot v w u]
    _ = hm.median (hm.median w p v) u v := by rw [hrot w p v, hpvw]
    _ = hm.median w (hm.median p u v) v := hm.median_assoc w p u v
    _ = hm.median w p v := by rw [hm.median_comm_right p u v, hpuv]
    _ = w := by rw [hrot w p v, hpvw]

private lemma IsMedianSpace.gate_maps_between {d : LambdaMetric Λ X} (hm : d.IsMedianSpace)
    {x p y u v : X} (hxy : d x y = d x p + d p y) :
    d (hm.median x u v) (hm.median y u v) =
      d (hm.median x u v) (hm.median p u v) + d (hm.median p u v) (hm.median y u v) := by
  set x' := hm.median x u v
  set y' := hm.median y u v
  set a := hm.median p u v
  set q := hm.median x' y' p
  have hx' : hm.median u v x' = x' := hm.median_eq_right_iff.mpr (hm.median_spec x u v).2.1
  have hy' : hm.median u v y' = y' := hm.median_eq_right_iff.mpr (hm.median_spec y u v).2.1
  have hq_uv : d u v = d u q + d q v :=
    hm.dist_eq_add_of_median_eq (hm.interval_convex hx' hy'
      (hm.median_eq_right_iff.mpr (hm.median_spec x' y' p).1))
  have hpaq : d p q = d p a + d a q := hm.gate_between hq_uv
  have haqx' : d a x' = d a q + d q x' :=
    (between_trans (between_symm (hm.median_spec x' y' p).2.2) hpaq).2
  have haqy' : d a y' = d a q + d q y' :=
    (between_trans (between_symm (hm.median_spec x' y' p).2.1) hpaq).2
  have hxqa : d x a = d x q + d q a := by
    have h1 := hm.gate_between (x := x) (hm.median_spec p u v).2.1
    have h2 := hm.gate_between (x := x) hq_uv
    rw [h1, h2, d.symm x' a, haqx', d.symm q x', d.symm a q, add_comm (d q a), add_assoc]
  have hyqa : d y a = d y q + d q a := by
    have h1 := hm.gate_between (x := y) (hm.median_spec p u v).2.1
    have h2 := hm.gate_between (x := y) hq_uv
    rw [h1, h2, d.symm y' a, haqy', d.symm q y', d.symm a q, add_comm (d q a), add_assoc]
  set s := hm.median x y a
  have hsqa : d s a = d s q + d q a := by
    apply hm.dist_eq_add_of_median_eq
    rw [hm.median_comm_right s a q, hm.median_assoc x y q a,
      hm.median_comm_right y q a, hm.median_eq_right_iff.mpr hyqa,
      hm.median_comm_right x q a, hm.median_eq_right_iff.mpr hxqa]
  have hasp : d a p = d a s + d s p := by
    have h := hm.gate_between (x := a) hxy
    rwa [hm.median_comm_left a x y, hm.median_comm_right x a y] at h
  have hle : 2 • d a q + (d p s + d s q) ≤ d p s + d s q := by
    calc 2 • d a q + (d p s + d s q) = (d p s + (d s q + d q a)) + d a q := by
          rw [two_nsmul, d.symm q a]; abel
      _ = (d p s + d s a) + d a q := by rw [← hsqa]
      _ = d p a + d a q := by rw [d.symm p s, d.symm s a, add_comm (d s p), ← hasp, d.symm a p]
      _ = d p q := hpaq.symm
      _ ≤ d p s + d s q := d.triangle p s q
  have haq : a = q := d.eq_zero_iff.mp (eq_zero_of_two_nsmul_eq_zero
    (eq_zero_of_add_le_right hle
      (by rw [two_nsmul]; exact add_nonneg (d.nonneg a q) (d.nonneg a q)))
    (d.nonneg a q))
  rw [haq]
  exact (hm.median_spec x' y' p).1

private lemma IsMedianSpace.median_distrib {d : LambdaMetric Λ X} (hm : d.IsMedianSpace)
    (x y z u v : X) :
    hm.median (hm.median x y z) u v = hm.median x (hm.median y u v) (hm.median z u v) := by
  set p := hm.median x y z
  set x' := hm.median x u v
  set y' := hm.median y u v
  set z' := hm.median z u v
  set a := hm.median p u v
  have hxay : d x' y' = d x' a + d a y' := hm.gate_maps_between (hm.median_spec x y z).1
  have hyaz : d y' z' = d y' a + d a z' := hm.gate_maps_between (hm.median_spec x y z).2.1
  have hxaz : d x' z' = d x' a + d a z' := hm.gate_maps_between (hm.median_spec x y z).2.2
  have hxx'y' : d y' x = d y' x' + d x' x :=
    between_symm (hm.gate_between (x := x) (hm.median_spec y u v).2.1)
  have hxx'z' : d z' x = d z' x' + d x' x :=
    between_symm (hm.gate_between (x := x) (hm.median_spec z u v).2.1)
  exact hm.eq_median_of_between
    (between_symm (between_trans hxx'y' (between_symm hxay)).1)
    hyaz
    (between_symm (between_trans hxx'z' (between_symm hxaz)).1)

/-- The canonical `MedianAlgebra` structure on any median `Λ`-metric space `hm : d.IsMedianSpace`,
with median operation `hm.median`. -/
@[instance_reducible, expose]
noncomputable def IsMedianSpace.toMedianAlgebra {d : LambdaMetric Λ X} (hm : d.IsMedianSpace) :
    MedianAlgebra X where
  median := hm.median
  median_comm_right x y z := by exact hm.median_comm_right x y z
  median_comm_left x y z := by exact hm.median_comm_left x y z
  median_self_left x y := by exact hm.median_self_left x y
  median_distrib x y z u v := by exact hm.median_distrib x y z u v

/-- Definitional formula for `MedianAlgebra.median` in `IsMedianSpace.toMedianAlgebra`. -/
theorem IsMedianSpace.toMedianAlgebra_median {d : LambdaMetric Λ X} (hm : d.IsMedianSpace)
    (x y z : X) : @MedianAlgebra.median X hm.toMedianAlgebra x y z = hm.median x y z :=
  rfl

/-- If `[MedianAlgebra X]` satisfies metric interval additivity
`median a b c = c → d a b = d a c + d c b`, then `d` is a median space with metric median
`MedianAlgebra.median`, and the Gromov product `d.gromovProduct c a b` equals the distance from
`c` to `MedianAlgebra.median a b c`. -/
theorem algebra_to_medianSpace [MedianAlgebra X]
    (hadd : ∀ a b c : X, MedianAlgebra.median a b c = c → d a b = d a c + d c b) :
    d.IsMedianSpace ∧
      ∀ a b c : X, d.gromovProduct c a b =
        ((d c (MedianAlgebra.median a b c) : Λ) : DivisibleHull Λ) := by
  have hmed_eq (a b c : X) :
      d a b = d a (MedianAlgebra.median a b c) + d (MedianAlgebra.median a b c) b ∧
      d b c = d b (MedianAlgebra.median a b c) + d (MedianAlgebra.median a b c) c ∧
      d a c = d a (MedianAlgebra.median a b c) + d (MedianAlgebra.median a b c) c := by
    refine ⟨hadd a b _ (MedianAlgebra.median_mem_interval a b c),
      hadd b c _ ?_, hadd a c _ ?_⟩
    · rw [MedianAlgebra.median_rotate a b c]; exact MedianAlgebra.median_mem_interval b c a
    · rw [MedianAlgebra.median_comm_right a b c]; exact MedianAlgebra.median_mem_interval a c b
  refine ⟨fun x y z ↦ ⟨MedianAlgebra.median x y z, hmed_eq x y z, fun m' ⟨hxy, hyz, hxz⟩ ↦ ?_⟩,
    fun a b c ↦ ?_⟩
  · have hmem_int (u v : X) (huv : d u v = d u m' + d m' v) :
        m' ∈ MedianAlgebra.interval u v := by
      let w := MedianAlgebra.median u v m'
      have hw_uv : d u v = d u w + d w v := hadd u v w (MedianAlgebra.median_mem_interval u v m')
      have hw_um' : d u m' = d u w + d w m' := hadd u m' w (by
        dsimp only [w]; rw [MedianAlgebra.median_comm_right u v m']
        exact MedianAlgebra.median_absorb_right u m' v)
      have hw_vm' : d v m' = d v w + d w m' := hadd v m' w (by
        dsimp only [w]
        rw [MedianAlgebra.median_comm_left u v m', MedianAlgebra.median_comm_right v u m']
        exact MedianAlgebra.median_absorb_right v m' u)
      have h2w : 2 • d w m' = 0 := add_left_cancel (a := d u v) (by
        calc d u v + 2 • d w m' = (d u w + d w v) + (d w m' + d w m') := by
              rw [← hw_uv, two_nsmul]
          _ = (d u w + d w m') + (d v w + d w m') := by rw [d.symm v w]; abel
          _ = d u m' + d v m' := by rw [← hw_um', ← hw_vm']
          _ = d u v + 0 := by rw [huv, d.symm v m', add_zero])
      exact d.eq_zero_iff.mp (eq_zero_of_two_nsmul_eq_zero h2w (d.nonneg w m'))
    have hall : m' ∈ MedianAlgebra.interval x y ∩ MedianAlgebra.interval y z ∩
        MedianAlgebra.interval z x :=
      ⟨⟨hmem_int x y hxy, hmem_int y z hyz⟩, MedianAlgebra.interval_comm x z ▸ hmem_int x z hxz⟩
    rwa [MedianAlgebra.interval_inter_interval_inter_interval, Set.mem_singleton_iff] at hall
  · obtain ⟨hab, hbc, hac⟩ := hmed_eq a b c
    rw [eq_comm, d.coe_eq_gromovProduct_iff, hac, hbc, hab,
      d.symm (MedianAlgebra.median a b c) c, d.symm (MedianAlgebra.median a b c) b, two_nsmul]
    abel

end MedianMetric

/-! ### Rank-1 Median Tree Characterization -/

private lemma coe_zero {Λ : Type*} [AddCommMonoid Λ] : ((0 : Λ) : DivisibleHull Λ) = 0 :=
  DivisibleHull.mk_zero 1

section RankOneTree

variable {Λ X : Type*} [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]

private lemma coe_le_coe_iff {a b : Λ} :
    (a : DivisibleHull Λ) ≤ (b : DivisibleHull Λ) ↔ a ≤ b := by
  simp

private lemma coe_min (a b : Λ) :
    ((min a b : Λ) : DivisibleHull Λ) = min (a : DivisibleHull Λ) b :=
  (OrderHomClass.mono (DivisibleHull.coeOrderAddMonoidHom Λ)).map_min

/-- In a `Λ`-tree, the intersection of segments `hd.segment x y` and `hd.segment x z` has the
form `hd.segment x m` for a unique point `m`. -/
theorem IsTree.exists_segment_inter_eq {d : LambdaMetric Λ X} (hd : d.IsTree) (x y z : X) :
    ∃ m : X, hd.segment x y ∩ hd.segment x z = hd.segment x m := by
  obtain ⟨p, q, hpq⟩ :=
    hd.exists_isSegment_inter (hd.isSegment_segment x y) (hd.isSegment_segment x z)
  have hx : x ∈ hd.segment x y ∩ hd.segment x z :=
    ⟨hd.left_mem_segment x y, hd.left_mem_segment x z⟩
  have hd_pq1 : d p q = |d x p - d x q| :=
    (hd.isSegment_segment x y).dist_eq_abs_sub hpq.left_mem.1 hpq.right_mem.1
  have hd_pq2 : d x p + d x q = d p q := by rw [d.symm x p]; exact hpq.dist_add_dist hx
  have hzero : d x p = 0 ∨ d x q = 0 := by
    rcases le_total (d x p) (d x q) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hd_pq1
      left
      refine eq_zero_of_two_nsmul_eq_zero (add_left_cancel (a := d x q) ?_) (d.nonneg x p)
      calc d x q + 2 • d x p = d x p + (d x p + d x q) := by rw [two_nsmul]; abel
        _ = d x p + (d x q - d x p) := by rw [hd_pq2, hd_pq1]
        _ = d x q + 0 := by abel
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hd_pq1
      right
      refine eq_zero_of_two_nsmul_eq_zero (add_left_cancel (a := d x p) ?_) (d.nonneg x q)
      calc d x p + 2 • d x q = (d x p + d x q) + d x q := by rw [two_nsmul]; abel
        _ = (d x p - d x q) + d x q := by rw [hd_pq2, hd_pq1]
        _ = d x p + 0 := by abel
  rcases hzero with hxp | hxq
  · obtain rfl := d.eq_zero_iff.mp hxp; exact ⟨q, hd.isSegment_iff_eq_segment.mp hpq⟩
  · obtain rfl := d.eq_zero_iff.mp hxq; exact ⟨p, hd.isSegment_iff_eq_segment.mp hpq.symm⟩

private lemma IsTree.dist_add_of_inter_eq_singleton_aux {d : LambdaMetric Λ X} (hd : d.IsTree)
    {y m z p q : X} (hinter : hd.segment y m ∩ hd.segment m z = {m})
    (hpq : d.IsSegment (hd.segment y m ∪ hd.segment m z) p q)
    (hp_mem : p ∈ hd.segment y m) (hq_mem : q ∈ hd.segment m z) :
    d y z = d y m + d m z := by
  have hy_mem : y ∈ hd.segment y m ∪ hd.segment m z := Or.inl (hd.left_mem_segment y m)
  have hz_mem : z ∈ hd.segment y m ∪ hd.segment m z := Or.inr (hd.right_mem_segment m z)
  have hm_mem : m ∈ hd.segment y m ∪ hd.segment m z := Or.inl (hd.right_mem_segment y m)
  by_cases hmy : d p m < d p y
  · have hpy_le : d p y ≤ d p q := by
      simpa [← hpq.dist_add_dist hy_mem] using le_add_of_nonneg_right (a := d p y) (d.nonneg y q)
    have hpm_le : d p m ≤ d p q := by
      simpa [← hpq.dist_add_dist hm_mem] using le_add_of_nonneg_right (a := d p m) (d.nonneg m q)
    have hy_mq : y ∈ hd.segment m q := by
      rw [hd.segment_eq_sep hpq hm_mem hpq.right_mem, uIcc_of_le hpm_le]
      exact ⟨hy_mem, hmy.le, hpy_le⟩
    have hy_eq : y = m := by
      rw [← Set.mem_singleton_iff, ← hinter]
      exact ⟨hd.left_mem_segment y m,
        hd.segment_subset (hd.isSegment_segment m z) (hd.left_mem_segment m z) hq_mem hy_mq⟩
    subst hy_eq; rw [d.refl, zero_add]
  · push Not at hmy
    by_cases hzm : d p z < d p m
    · have hz_pm : z ∈ hd.segment p m := by
        rw [hd.segment_eq_sep hpq hpq.left_mem hm_mem, d.refl, uIcc_of_le (d.nonneg p m)]
        exact ⟨hz_mem, d.nonneg p z, hzm.le⟩
      have hz_eq : z = m := by
        rw [← Set.mem_singleton_iff, ← hinter]
        exact ⟨hd.segment_subset (hd.isSegment_segment y m) hp_mem (hd.right_mem_segment y m) hz_pm,
          hd.right_mem_segment m z⟩
      subst hz_eq; rw [d.refl, add_zero]
    · push Not at hzm
      rw [hpq.dist_eq_abs_sub hy_mem hz_mem, hpq.dist_eq_abs_sub hy_mem hm_mem,
        hpq.dist_eq_abs_sub hm_mem hz_mem, abs_of_nonpos (sub_nonpos.mpr (hmy.trans hzm)), neg_sub,
        abs_of_nonpos (sub_nonpos.mpr hmy), neg_sub, abs_of_nonpos (sub_nonpos.mpr hzm), neg_sub]
      abel

private lemma IsTree.dist_add_of_inter_eq_singleton {d : LambdaMetric Λ X} (hd : d.IsTree)
    {y m z : X} (hinter : hd.segment y m ∩ hd.segment m z = {m}) :
    d y z = d y m + d m z := by
  obtain ⟨p, q, hpq⟩ := hd.exists_isSegment_union
    (hd.isSegment_segment y m) (hd.isSegment_segment m z) hinter
  rcases hpq.left_mem with hp1 | hp2 <;> rcases hpq.right_mem with hq1 | hq2
  · have hz_eq : z = m := by
      rw [← Set.mem_singleton_iff, ← hinter]
      exact ⟨hd.segment_subset (hd.isSegment_segment y m) hp1 hq1
        ((hd.isSegment_iff_eq_segment.mp hpq) ▸ Or.inr (hd.right_mem_segment m z)),
        hd.right_mem_segment m z⟩
    subst hz_eq; rw [d.refl, add_zero]
  · exact hd.dist_add_of_inter_eq_singleton_aux hinter hpq hp1 hq2
  · have hinter' : hd.segment z m ∩ hd.segment m y = {m} := by
      rw [hd.segment_comm z m, hd.segment_comm m y, Set.inter_comm]; exact hinter
    have hpq' : d.IsSegment (hd.segment z m ∪ hd.segment m y) p q := by
      rw [hd.segment_comm z m, hd.segment_comm m y, Set.union_comm]; exact hpq
    have hzy := hd.dist_add_of_inter_eq_singleton_aux hinter' hpq'
      (hd.segment_comm z m ▸ hp2) (hd.segment_comm m y ▸ hq1)
    rw [d.symm y z, d.symm y m, d.symm m z, add_comm]; exact hzy
  · have hy_eq : y = m := by
      rw [← Set.mem_singleton_iff, ← hinter]
      exact ⟨hd.left_mem_segment y m, hd.segment_subset (hd.isSegment_segment m z) hp2 hq2
        ((hd.isSegment_iff_eq_segment.mp hpq) ▸ Or.inl (hd.left_mem_segment y m))⟩
    subst hy_eq; rw [d.refl, zero_add]

private lemma IsTree.segment_inter_eq_singleton_of_inter_eq {d : LambdaMetric Λ X} (hd : d.IsTree)
    {x y z m : X} (hm : hd.segment x y ∩ hd.segment x z = hd.segment x m) :
    hd.segment y m ∩ hd.segment m z = {m} := by
  have hm_inter : m ∈ hd.segment x y ∩ hd.segment x z := hm.symm ▸ hd.right_mem_segment x m
  have hsub1 : hd.segment y m ⊆ hd.segment x y :=
    hd.segment_subset (hd.isSegment_segment x y) (hd.right_mem_segment x y) hm_inter.1
  have hsub2 : hd.segment m z ⊆ hd.segment x z :=
    hd.segment_subset (hd.isSegment_segment x z) hm_inter.2 (hd.right_mem_segment x z)
  ext w
  refine ⟨fun ⟨hw1, hw2⟩ ↦ ?_, fun hw ↦ ?_⟩
  · rw [Set.mem_singleton_iff]
    have h1 : d x w + d w m = d x m :=
      (hd.isSegment_segment x m).dist_add_dist (hm ▸ ⟨hsub1 hw1, hsub2 hw2⟩)
    have hw_sep : d x w ∈ uIcc (d x m) (d x z) := by
      have hsep := hd.segment_eq_sep (hd.isSegment_segment x z) hm_inter.2
        (hd.right_mem_segment x z)
      exact ((hsep ▸ hw2 : w ∈ {v ∈ hd.segment x z | d x v ∈ uIcc (d x m) (d x z)})).2
    have hxm_le : d x m ≤ d x z := by
      have h2 := (hd.isSegment_segment x z).dist_add_dist hm_inter.2
      simpa [← h2] using le_add_of_nonneg_right (a := d x m) (d.nonneg m z)
    rw [uIcc_of_le hxm_le] at hw_sep
    have hle : d w m + d x m ≤ d x m := by
      calc d w m + d x m ≤ d w m + d x w := add_le_add_right hw_sep.1 (d w m)
        _ = d x m := by rw [add_comm, h1]
    exact d.eq_zero_iff.mp (eq_zero_of_add_le_right hle (d.nonneg w m))
  · rw [Set.mem_singleton_iff] at hw; subst hw
    exact ⟨hd.right_mem_segment y w, hd.left_mem_segment w z⟩

/-- In a `Λ`-tree, `u ∈ hd.segment x y` if and only if `d x u + d u y = d x y`. -/
theorem IsTree.mem_segment_iff_dist_add_dist {d : LambdaMetric Λ X} (hd : d.IsTree)
    {x y u : X} : u ∈ hd.segment x y ↔ d x u + d u y = d x y := by
  refine ⟨fun hu ↦ (hd.isSegment_segment x y).dist_add_dist hu, fun hadd ↦ ?_⟩
  obtain ⟨m, hm⟩ := hd.exists_segment_inter_eq x y u
  have hm_inter : m ∈ hd.segment x y ∩ hd.segment x u := hm.symm ▸ hd.right_mem_segment x m
  have hyu : d y u = d y m + d m u :=
    hd.dist_add_of_inter_eq_singleton (hd.segment_inter_eq_singleton_of_inter_eq hm)
  have h1 : d x m + d m y = d x y := (hd.isSegment_segment x y).dist_add_dist hm_inter.1
  have h2 : d x m + d m u = d x u := (hd.isSegment_segment x u).dist_add_dist hm_inter.2
  have h2m : 2 • d m u = 0 := add_left_cancel (a := d x m + d m y) (by
    calc (d x m + d m y) + 2 • d m u = (d x m + d m u) + (d m u + d m y) := by rw [two_nsmul]; abel
      _ = d x u + (d y m + d m u) := by rw [h2, d.symm m y, add_comm (d m u) (d y m)]
      _ = d x u + d u y := by rw [d.symm u y, hyu]
      _ = (d x m + d m y) + 0 := by rw [hadd, ← h1, add_zero])
  obtain rfl := d.eq_zero_iff.mp (eq_zero_of_two_nsmul_eq_zero h2m (d.nonneg m u))
  exact hm_inter.1

private lemma IsTree.isMetricMedian_of_inter_eq {d : LambdaMetric Λ X} (hd : d.IsTree)
    {x y z m : X} (hm : hd.segment x y ∩ hd.segment x z = hd.segment x m) :
    d x y = d x m + d m y ∧ d y z = d y m + d m z ∧ d x z = d x m + d m z := by
  have hm_inter : m ∈ hd.segment x y ∩ hd.segment x z := hm.symm ▸ hd.right_mem_segment x m
  exact ⟨((hd.isSegment_segment x y).dist_add_dist hm_inter.1).symm,
    hd.dist_add_of_inter_eq_singleton (hd.segment_inter_eq_singleton_of_inter_eq hm),
    ((hd.isSegment_segment x z).dist_add_dist hm_inter.2).symm⟩

/-- Every `Λ`-tree is a median space (`IsMedianSpace d`). -/
theorem IsTree.isMedianSpace {d : LambdaMetric Λ X} (hd : d.IsTree) : d.IsMedianSpace := by
  intro x y z
  obtain ⟨m, hm⟩ := hd.exists_segment_inter_eq x y z
  obtain ⟨hxy, hyz, hxz⟩ := hd.isMetricMedian_of_inter_eq hm
  refine ⟨m, ⟨hxy, hyz, hxz⟩, fun m' ⟨hxy', hyz', hxz'⟩ ↦ ?_⟩
  have hm'_xm : m' ∈ hd.segment x m :=
    hm ▸ ⟨hd.mem_segment_iff_dist_add_dist.mpr hxy'.symm,
      hd.mem_segment_iff_dist_add_dist.mpr hxz'.symm⟩
  have h1 : d x m' + d m' m = d x m := (hd.isSegment_segment x m).dist_add_dist hm'_xm
  have hm'y : d m' y = d m' m + d m y :=
    add_left_cancel (a := d x m') (by rw [← hxy', hxy, ← h1, add_assoc])
  have hm'z : d m' z = d m' m + d m z :=
    add_left_cancel (a := d x m') (by rw [← hxz', hxz, ← h1, add_assoc])
  have h2m : 2 • d m' m = 0 := add_left_cancel (a := d m y + d m z) (by
    calc (d m y + d m z) + 2 • d m' m = (d m' m + d m y) + (d m' m + d m z) := by
          rw [two_nsmul]; abel
      _ = d y m' + d m' z := by rw [← hm'y, ← hm'z, d.symm m' y]
      _ = (d m y + d m z) + 0 := by rw [← hyz', hyz, d.symm y m, add_zero])
  exact d.eq_zero_iff.mp (eq_zero_of_two_nsmul_eq_zero h2m (d.nonneg m' m))

/-- Every `Λ`-tree is `0`-Gromov hyperbolic (`IsGromovHyperbolicWith 0`). -/
theorem IsTree.isGromovHyperbolicWith_zero {d : LambdaMetric Λ X} (hd : d.IsTree) :
    d.IsGromovHyperbolicWith 0 := by
  intro p x y z
  obtain ⟨m₁, hm₁_spec, _⟩ := hd.isMedianSpace p x z
  obtain ⟨m₂, hm₂_spec, _⟩ := hd.isMedianSpace p y z
  obtain ⟨m₃, hm₃_spec, hm₃_uniq⟩ := hd.isMedianSpace p x y
  have hgp {a b m : X} (h : d p a = d p m + d m a ∧ d a b = d a m + d m b ∧
      d p b = d p m + d m b) : d.gromovProduct p a b = (d p m : DivisibleHull Λ) := by
    rw [eq_comm, d.coe_eq_gromovProduct_iff, d.symm a p, d.symm b p, h.1, h.2.1, h.2.2,
      d.symm m a, two_nsmul]
    abel
  rw [hgp hm₁_spec, hgp hm₂_spec, hgp hm₃_spec, add_zero]
  have hm₁_pz : m₁ ∈ hd.segment p z := hd.mem_segment_iff_dist_add_dist.mpr hm₁_spec.2.2.symm
  have hm₂_pz : m₂ ∈ hd.segment p z := hd.mem_segment_iff_dist_add_dist.mpr hm₂_spec.2.2.symm
  have hm₁_px : m₁ ∈ hd.segment p x := hd.mem_segment_iff_dist_add_dist.mpr hm₁_spec.1.symm
  have hm₂_py : m₂ ∈ hd.segment p y := hd.mem_segment_iff_dist_add_dist.mpr hm₂_spec.1.symm
  have hle_m₃ (w : X) (hw_x : w ∈ hd.segment p x) (hw_y : w ∈ hd.segment p y) :
      d p w ≤ d p m₃ := by
    obtain ⟨m', hm'⟩ := hd.exists_segment_inter_eq p x y
    rw [← hm₃_uniq m' (hd.isMetricMedian_of_inter_eq hm')]
    have hw_m' : w ∈ hd.segment p m' := hm' ▸ ⟨hw_x, hw_y⟩
    have h1 := (hd.isSegment_segment p m').dist_add_dist hw_m'
    simpa [← h1] using le_add_of_nonneg_right (a := d p w) (d.nonneg w m')
  have hsub_seg {u v : X} (hu : u ∈ hd.segment p z) (hv : v ∈ hd.segment p z)
      (huv : d p u ≤ d p v) : u ∈ hd.segment p v := by
    rw [hd.segment_eq_sep (hd.isSegment_segment p z) (hd.left_mem_segment p z) hv, d.refl,
      uIcc_of_le (d.nonneg p v)]
    exact ⟨hu, d.nonneg p u, huv⟩
  rcases le_total (d p m₁) (d p m₂) with h12 | h21
  · refine (min_le_left _ _).trans (coe_le_coe_iff.mpr (hle_m₃ m₁ hm₁_px ?_))
    exact hd.segment_subset (hd.isSegment_segment p y) (hd.left_mem_segment p y) hm₂_py
      (hsub_seg hm₁_pz hm₂_pz h12)
  · refine (min_le_right _ _).trans (coe_le_coe_iff.mpr (hle_m₃ m₂ ?_ hm₂_py))
    exact hd.segment_subset (hd.isSegment_segment p x) (hd.left_mem_segment p x) hm₁_px
      (hsub_seg hm₂_pz hm₁_pz h21)

/-- In a `Λ`-tree, every Gromov product `d.gromovProduct p x y` lies in `Λ`. -/
theorem IsTree.exists_coe_eq_gromovProduct {d : LambdaMetric Λ X} (hd : d.IsTree) (p x y : X) :
    ∃ c : Λ, (c : DivisibleHull Λ) = d.gromovProduct p x y := by
  obtain ⟨m, ⟨h1, h2, h3⟩, _⟩ := hd.isMedianSpace p x y
  refine ⟨d p m, ?_⟩
  rw [d.coe_eq_gromovProduct_iff, d.symm x p, d.symm y p, h1, h2, h3, d.symm m x, two_nsmul]
  abel

/-- Every `0`-Gromov hyperbolic `Λ`-metric space carrying a metrically additive `MedianAlgebra`
has median rank at most `1` (`MedianAlgebra.HasFiniteMedianRank X 1`, i.e., admits no embedded
`2`-cube `Fin 2 → Bool`). -/
theorem hasFiniteMedianRank_one_of_isGromovHyperbolicWith_zero {d : LambdaMetric Λ X}
    (hhyp : d.IsGromovHyperbolicWith 0) [MedianAlgebra X]
    (hadd : ∀ a b c : X, MedianAlgebra.median a b c = c → d a b = d a c + d c b) :
    MedianAlgebra.HasFiniteMedianRank X 1 := by
  intro f hinj
  let b00 : Fin 2 → Bool := fun _ ↦ false
  let b10 : Fin 2 → Bool := fun i ↦ decide (i = 0)
  let b01 : Fin 2 → Bool := fun i ↦ decide (i = 1)
  let b11 : Fin 2 → Bool := fun _ ↦ true
  have hm1 : MedianAlgebra.median b00 b11 b10 = b10 := by ext i; fin_cases i <;> rfl
  have hm2 : MedianAlgebra.median b00 b11 b01 = b01 := by ext i; fin_cases i <;> rfl
  have hm3 : MedianAlgebra.median b10 b01 b00 = b00 := by ext i; fin_cases i <;> rfl
  have hd1 := hadd _ _ _ (by rw [← f.map_median, hm1])
  have hd2 := hadd _ _ _ (by rw [← f.map_median, hm2])
  have hd3 := hadd _ _ _ (by rw [← f.map_median, hm3])
  have hgp1 : d.gromovProduct (f b00) (f b10) (f b11) = (d (f b00) (f b10) : DivisibleHull Λ) := by
    rw [eq_comm, d.coe_eq_gromovProduct_iff, d.symm (f b11) (f b00), hd1,
      d.symm (f b10) (f b00), two_nsmul]; abel
  have hgp2 : d.gromovProduct (f b00) (f b01) (f b11) = (d (f b00) (f b01) : DivisibleHull Λ) := by
    rw [eq_comm, d.coe_eq_gromovProduct_iff, d.symm (f b11) (f b00), hd2,
      d.symm (f b01) (f b00), two_nsmul]; abel
  have hgp3 : d.gromovProduct (f b00) (f b10) (f b01) = 0 := by
    rw [eq_comm, ← coe_zero, d.coe_eq_gromovProduct_iff, hd3,
      d.symm (f b01) (f b00), two_nsmul, zero_add]; abel
  have h4 := hhyp (f b00) (f b10) (f b01) (f b11)
  rw [hgp1, hgp2, hgp3, add_zero, ← coe_zero (Λ := Λ), ← coe_min, coe_le_coe_iff] at h4
  rcases min_le_iff.mp h4 with h10 | h01
  · exact absurd (congrFun (hinj (d.eq_zero_iff.mp (le_antisymm h10 (d.nonneg _ _)))) 0) (by decide)
  · exact absurd (congrFun (hinj (d.eq_zero_iff.mp (le_antisymm h01 (d.nonneg _ _)))) 1) (by decide)

/-- A `Λ`-tree carrying any metrically additive `MedianAlgebra` has median rank at most `1`. -/
theorem IsTree.hasFiniteMedianRank_one {d : LambdaMetric Λ X} (hd : d.IsTree) [MedianAlgebra X]
    (hadd : ∀ a b c : X, MedianAlgebra.median a b c = c → d a b = d a c + d c b) :
    MedianAlgebra.HasFiniteMedianRank X 1 :=
  hasFiniteMedianRank_one_of_isGromovHyperbolicWith_zero hd.isGromovHyperbolicWith_zero hadd

/-- **Converse tree characterization via `0`-hyperbolicity** (Chiswell Theorem 2.1.7): a geodesic
`Λ`-metric space that is `0`-Gromov hyperbolic and has `Λ`-valued Gromov products at a basepoint
`p` is a `Λ`-tree. -/
theorem isTree_of_isGeodesic_of_isGromovHyperbolicWith_zero {d : LambdaMetric Λ X}
    (hgeo : d.IsGeodesic) (hhyp : d.IsGromovHyperbolicWith 0) (p : X)
    (hint : ∀ x y : X, ∃ c : Λ, (c : DivisibleHull Λ) = d.gromovProduct p x y) :
    d.IsTree := by
  have hint_all (q x y : X) : ∃ c : Λ, (c : DivisibleHull Λ) = d.gromovProduct q x y := by
    obtain ⟨c₁, hc₁⟩ := hint x y
    obtain ⟨c₂, hc₂⟩ := hint x q
    obtain ⟨c₃, hc₃⟩ := hint y q
    rw [d.coe_eq_gromovProduct_iff] at hc₁ hc₂ hc₃
    refine ⟨d q p + c₁ - c₂ - c₃, ?_⟩
    rw [d.coe_eq_gromovProduct_iff, two_nsmul]
    calc (d q p + c₁ - c₂ - c₃) + (d q p + c₁ - c₂ - c₃)
          = (d q p + d q p) + 2 • c₁ - 2 • c₂ - 2 • c₃ := by
            rw [two_nsmul, two_nsmul, two_nsmul]; abel
      _ = (d q p + d q p) + (d x p + d y p - d x y) -
            (d x p + d q p - d x q) - (d y p + d q p - d y q) := by rw [hc₁, hc₂, hc₃]
      _ = d x q + d y q - d x y := by abel
  have hseg_char {σ : Set X} {x y : X} (hσ : d.IsSegment σ x y) :
      σ = {u : X | d x u + d u y = d x y} := by
    ext u
    refine ⟨fun hu ↦ hσ.dist_add_dist hu, fun hadd ↦ ?_⟩
    change d x u + d u y = d x y at hadd
    have hle : d x u ≤ d x y := by
      simpa [← hadd] using le_add_of_nonneg_right (a := d x u) (d.nonneg u y)
    obtain ⟨v, hv_mem, hxv⟩ := hσ.exists_dist_eq hσ.left_mem hσ.right_mem (d.nonneg x u) hle
    have h1 : d.gromovProduct x u y = (d x u : DivisibleHull Λ) := by
      rw [eq_comm, d.coe_eq_gromovProduct_iff, d.symm u x, d.symm y x, ← hadd, two_nsmul]; abel
    have h2 : d.gromovProduct x v y = (d x u : DivisibleHull Λ) := by
      rw [eq_comm, d.coe_eq_gromovProduct_iff, d.symm v x, d.symm y x,
        ← hσ.dist_add_dist hv_mem, hxv, two_nsmul]; abel
    have h4 := hhyp x u v y
    rw [h1, h2, min_self, add_zero, d.coe_le_gromovProduct_iff, d.symm u x, d.symm v x, hxv,
      two_nsmul] at h4
    have hle_uv : d u v + (d x u + d x u) ≤ d x u + d x u := by
      simpa [sub_add_cancel] using add_le_add_left h4 (d u v)
    obtain rfl := d.eq_zero_iff.mp (eq_zero_of_add_le_right hle_uv (d.nonneg u v))
    exact hv_mem
  have h_eq_of_dist_eq {σ : Set X} {x y u v : X} (hσ : d.IsSegment σ x y)
      (hu : u ∈ σ) (hv : v ∈ σ) (hdist : d x u = d x v) : u = v := by
    have huv := hσ.dist_eq_abs_sub hu hv
    rw [hdist, sub_self, abs_zero] at huv
    exact d.eq_zero_iff.mp huv
  have h_common_pt {σ τ : Set X} {a b₁ b₂ : X} (hσ : d.IsSegment σ a b₁)
      (hτ : d.IsSegment τ a b₂) :
      ∃ c : Λ, (c : DivisibleHull Λ) = d.gromovProduct a b₁ b₂ ∧
        ∃ u : X, u ∈ σ ∧ u ∈ τ ∧ d a u = c := by
    obtain ⟨c, hc_eq⟩ := hint_all a b₁ b₂
    have hc_nonneg : 0 ≤ c := by
      have h0 := d.gromovProduct_nonneg a b₁ b₂
      rwa [← hc_eq, ← coe_zero (Λ := Λ), coe_le_coe_iff] at h0
    have hc_le1 : c ≤ d a b₁ := by
      have h0 := d.gromovProduct_le_left a b₁ b₂
      rwa [← hc_eq, coe_le_coe_iff, d.symm b₁ a] at h0
    have hc_le2 : c ≤ d a b₂ := by
      have h0 := d.gromovProduct_le_right a b₁ b₂
      rwa [← hc_eq, coe_le_coe_iff, d.symm b₂ a] at h0
    obtain ⟨u, hu_σ, hau⟩ := hσ.exists_dist_eq hσ.left_mem hσ.right_mem hc_nonneg hc_le1
    obtain ⟨v, hv_τ, hav⟩ := hτ.exists_dist_eq hτ.left_mem hτ.right_mem hc_nonneg hc_le2
    have hub₁ : d.gromovProduct a u b₁ = (c : DivisibleHull Λ) := by
      rw [eq_comm, d.coe_eq_gromovProduct_iff]
      have hadd := hσ.dist_add_dist hu_σ
      rw [hau] at hadd
      rw [d.symm u a, d.symm b₁ a, hau, two_nsmul, ← hadd]; abel
    have hvb₂ : d.gromovProduct a v b₂ = (c : DivisibleHull Λ) := by
      rw [eq_comm, d.coe_eq_gromovProduct_iff]
      have hadd := hτ.dist_add_dist hv_τ
      rw [hav] at hadd
      rw [d.symm v a, d.symm b₂ a, hav, two_nsmul, ← hadd]; abel
    have h1 := hhyp a u b₂ b₁
    rw [hub₁, d.gromovProduct_comm a b₂ b₁, ← hc_eq, min_self, add_zero] at h1
    have h2 := hhyp a u v b₂; rw [add_zero] at h2
    have hc_le_uv : (c : DivisibleHull Λ) ≤ d.gromovProduct a u v :=
      (le_min h1 (by rw [hvb₂])).trans h2
    rw [d.coe_le_gromovProduct_iff, d.symm u a, d.symm v a, hau, hav, two_nsmul] at hc_le_uv
    have hle_uv : d u v + (c + c) ≤ c + c := by
      simpa [sub_add_cancel] using add_le_add_left hc_le_uv (d u v)
    obtain rfl := d.eq_zero_iff.mp (eq_zero_of_add_le_right hle_uv (d.nonneg u v))
    exact ⟨c, hc_eq, u, hu_σ, hv_τ, hau⟩
  refine
    { nonempty := ⟨p⟩
      isGeodesic := hgeo
      exists_isSegment_union := fun {σ τ x y z} hσ hτ hinter ↦ ?_
      exists_isSegment_inter := fun {σ τ x y z} hσ hτ ↦ ?_ }
  · obtain ⟨c, hc_eq, u, hu_σ, hu_τ, hyu⟩ := h_common_pt hσ.symm hτ
    have hc := d.coe_eq_gromovProduct_iff.mp hc_eq
    have hu_y : u = y := by rw [← Set.mem_singleton_iff, ← hinter]; exact ⟨hu_σ, hu_τ⟩
    obtain rfl := hu_y.symm
    rw [d.refl] at hyu; rw [← hyu, two_nsmul, zero_add] at hc
    have hxyz : d x z = d x y + d y z := by
      rw [d.symm z y] at hc
      simpa [sub_add_cancel, zero_add, eq_comm] using congrArg (· + d x z) hc.symm
    obtain ⟨ρ, hρ⟩ := hgeo x z
    refine ⟨x, z, ?_⟩
    have heq : σ ∪ τ = ρ := by
      rw [hseg_char hσ, hseg_char hτ, hseg_char hρ]
      ext w
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
      · rcases hw with hw1 | hw2
        · exact ((between_trans hxyz hw1.symm).1).symm
        · exact (between_symm (between_trans (between_symm hxyz) (between_symm hw2.symm)).1).symm
      · rcases le_total (d x w) (d x y) with hle | hle
        · left
          obtain ⟨w', hw'_σ, hxw'⟩ := hσ.exists_dist_eq hσ.left_mem hσ.right_mem (d.nonneg x w) hle
          have hw'_ρ : w' ∈ ρ := by
            rw [hseg_char hρ]
            exact ((between_trans hxyz (hσ.dist_add_dist hw'_σ).symm).1).symm
          obtain rfl := h_eq_of_dist_eq hρ ((hseg_char hρ).symm ▸ hw) hw'_ρ hxw'.symm
          exact hσ.dist_add_dist hw'_σ
        · right
          have hwz_le : d w z ≤ d y z := by
            have hle' := add_le_add_left hle (d w z)
            rw [hw, hxyz] at hle'; exact le_of_add_le_add_left hle'
          obtain ⟨w', hw'_τ, hzw'⟩ := hτ.symm.exists_dist_eq hτ.right_mem hτ.left_mem
            (d.nonneg z w) (by rwa [d.symm z w, d.symm z y])
          have hw'z_eq : d w' z = d w z := by rw [d.symm w' z, d.symm w z, hzw']
          have hw'_ρ : w' ∈ ρ := by
            rw [hseg_char hρ]
            exact (between_symm (between_trans (between_symm hxyz)
              (hτ.symm.dist_add_dist hw'_τ).symm).1).symm
          have hxw_eq : d x w = d x w' := add_right_cancel (b := d w z) (by
            rw [hw, ← hρ.dist_add_dist hw'_ρ, hw'z_eq])
          obtain rfl := h_eq_of_dist_eq hρ ((hseg_char hρ).symm ▸ hw) hw'_ρ hxw_eq
          exact hτ.dist_add_dist hw'_τ
    rwa [heq]
  · obtain ⟨c, hc_eq, w, hw_σ, hw_τ, hxw⟩ := h_common_pt hσ hτ
    obtain ⟨ρ, hρ⟩ := hgeo x w
    refine ⟨x, w, ?_⟩
    have heq : σ ∩ τ = ρ := by
      rw [hseg_char hσ, hseg_char hτ, hseg_char hρ]
      ext u
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨fun ⟨hu1, hu2⟩ ↦ ?_, fun hu ↦ ?_⟩
      · have huy : d.gromovProduct x u y = (d x u : DivisibleHull Λ) := by
          rw [eq_comm, d.coe_eq_gromovProduct_iff, d.symm u x, d.symm y x, ← hu1, two_nsmul]; abel
        have huz : d.gromovProduct x u z = (d x u : DivisibleHull Λ) := by
          rw [eq_comm, d.coe_eq_gromovProduct_iff, d.symm u x, d.symm z x, ← hu2, two_nsmul]; abel
        have h3 := hhyp x y z u
        rw [d.gromovProduct_comm x y u, d.gromovProduct_comm x z u, huy, huz, min_self, add_zero,
          ← hc_eq, coe_le_coe_iff] at h3
        have huw : d u w = |d x u - d x w| :=
          hσ.dist_eq_abs_sub ((hseg_char hσ).symm ▸ hu1) hw_σ
        rw [hxw, abs_of_nonpos (sub_nonpos.mpr h3), neg_sub] at huw
        rw [huw, hxw]; abel
      · exact ⟨((between_trans (hσ.dist_add_dist hw_σ).symm hu.symm).1).symm,
          ((between_trans (hτ.dist_add_dist hw_τ).symm hu.symm).1).symm⟩
    rwa [heq]

/-- **Bowditch / Chiswell rank-1 median tree theorem**: a geodesic `Λ`-metric space carrying a
metrically additive `MedianAlgebra` of median rank at most `1`
(`MedianAlgebra.HasFiniteMedianRank X 1`) is a `Λ`-tree. -/
theorem isTree_of_isGeodesic_of_medianAlgebra_of_hasFiniteMedianRank_one [Nonempty X]
    {d : LambdaMetric Λ X} (hgeo : d.IsGeodesic) [MedianAlgebra X]
    (hadd : ∀ a b c : X, MedianAlgebra.median a b c = c → d a b = d a c + d c b)
    (hrank : MedianAlgebra.HasFiniteMedianRank X 1) : d.IsTree := by
  obtain ⟨_, hgp⟩ := algebra_to_medianSpace d hadd
  have hhyp : d.IsGromovHyperbolicWith 0 := by
    intro p x y z
    rw [hgp x z p, hgp y z p, hgp x y p, add_zero, ← coe_min, coe_le_coe_iff]
    by_contra! hgt
    obtain ⟨hlt1, hlt2⟩ := lt_min_iff.mp hgt
    let m₁ := MedianAlgebra.median p x z
    let m₂ := MedianAlgebra.median p y z
    let m₃ := MedianAlgebra.median p x y
    let o := MedianAlgebra.median p m₁ m₂
    let c := MedianAlgebra.median z m₁ m₂
    have hm₁_pz : MedianAlgebra.median p z m₁ = m₁ :=
      MedianAlgebra.mem_interval_iff.mp (by
        dsimp only [m₁]; rw [MedianAlgebra.median_comm_right]
        exact MedianAlgebra.median_mem_interval p z x)
    have hm₂_pz : MedianAlgebra.median p z m₂ = m₂ :=
      MedianAlgebra.mem_interval_iff.mp (by
        dsimp only [m₂]; rw [MedianAlgebra.median_comm_right]
        exact MedianAlgebra.median_mem_interval p z y)
    have hoab : MedianAlgebra.median o m₁ m₂ = o := MedianAlgebra.median_absorb_left p m₁ m₂
    have hcab : MedianAlgebra.median c m₁ m₂ = c := MedianAlgebra.median_absorb_left z m₁ m₂
    have hpca : MedianAlgebra.median p c m₁ = m₁ := by
      have hd := MedianAlgebra.median_distrib p z m₁ m₁ m₂
      rw [hm₁_pz, MedianAlgebra.median_self_left] at hd; exact hd.symm
    have hoca : MedianAlgebra.median o c m₁ = m₁ := by
      calc MedianAlgebra.median o c m₁
            = MedianAlgebra.median p (MedianAlgebra.median m₁ c m₁)
                (MedianAlgebra.median m₂ c m₁) := MedianAlgebra.median_distrib p m₁ m₂ c m₁
        _ = MedianAlgebra.median p m₁ c := by
            rw [MedianAlgebra.median_self_mid, MedianAlgebra.median_rotate m₂ c m₁, hcab]
        _ = m₁ := by rw [MedianAlgebra.median_comm_right, hpca]
    have hpcb : MedianAlgebra.median p c m₂ = m₂ := by
      have hd := MedianAlgebra.median_distrib p z m₂ m₁ m₂
      rw [hm₂_pz, MedianAlgebra.median_self_mid] at hd; exact hd.symm
    have hocb : MedianAlgebra.median o c m₂ = m₂ := by
      calc MedianAlgebra.median o c m₂
            = MedianAlgebra.median p (MedianAlgebra.median m₁ c m₂)
                (MedianAlgebra.median m₂ c m₂) := MedianAlgebra.median_distrib p m₁ m₂ c m₂
        _ = MedianAlgebra.median p c m₂ := by
            rw [MedianAlgebra.median_comm_left m₁ c m₂, hcab, MedianAlgebra.median_self_mid]
        _ = m₂ := hpcb
    let φFun : (Fin 2 → Bool) → X := fun v ↦
      match v 0, v 1 with
      | false, false => o
      | true, false => m₁
      | false, true => m₂
      | true, true => c
    have hφ_med : ∀ u v w : Fin 2 → Bool,
        φFun (MedianAlgebra.median u v w) = MedianAlgebra.median (φFun u) (φFun v) (φFun w) := by
      intro u v w
      have h1' : MedianAlgebra.median m₁ m₂ o = o := by
        rw [← MedianAlgebra.median_rotate o m₁ m₂, hoab]
      have h2' : MedianAlgebra.median m₁ m₂ c = c := by
        rw [← MedianAlgebra.median_rotate c m₁ m₂, hcab]
      have h3' : MedianAlgebra.median m₂ o c = m₂ := by
        rw [← MedianAlgebra.median_rotate c m₂ o, ← MedianAlgebra.median_rotate o c m₂, hocb]
      have h4' : MedianAlgebra.median m₁ o c = m₁ := by
        rw [← MedianAlgebra.median_rotate c m₁ o, ← MedianAlgebra.median_rotate o c m₁, hoca]
      cases hu0 : u 0 <;> cases hu1 : u 1 <;> cases hv0 : v 0 <;> cases hv1 : v 1 <;>
        cases hw0 : w 0 <;> cases hw1 : w 1 <;>
        simp [φFun, Pi.median_apply, hu0, hu1, hv0, hv1, hw0, hw1, hoab, hcab, hoca, hocb,
          h1', h2', h3', h4', MedianAlgebra.median_comm_left, MedianAlgebra.median_comm_right]
    let φ : MedianHom (Fin 2 → Bool) X := ⟨φFun, hφ_med⟩
    have hle_m₃_of_mem {w : X} (hwx : w ∈ MedianAlgebra.interval p x)
        (hwy : w ∈ MedianAlgebra.interval p y) : d p w ≤ d p m₃ := by
      have hw_pm₃ : MedianAlgebra.median p m₃ w = w := by
        calc MedianAlgebra.median p m₃ w = MedianAlgebra.median (MedianAlgebra.median p x y) p w :=
              MedianAlgebra.median_comm_left p m₃ w
          _ = MedianAlgebra.median p (MedianAlgebra.median x p w) (MedianAlgebra.median y p w) :=
              MedianAlgebra.median_distrib p x y p w
          _ = MedianAlgebra.median p w w := by
              rw [MedianAlgebra.median_comm_left x p w, hwx, MedianAlgebra.median_comm_left y p w,
                hwy]
          _ = w := MedianAlgebra.median_self_right p w
      simpa [← hadd p m₃ w hw_pm₃] using le_add_of_nonneg_right (a := d p w) (d.nonneg w m₃)
    have h_m₁_ne_o : m₁ ≠ o := fun heq ↦ by
      have hm₁_py : m₁ ∈ MedianAlgebra.interval p y :=
        MedianAlgebra.interval_subset_of_mem (MedianAlgebra.median_mem_interval p y z)
          (by rw [MedianAlgebra.mem_interval_iff, MedianAlgebra.median_comm_right]; exact heq.symm)
      have hd_le := hle_m₃_of_mem (MedianAlgebra.median_mem_interval p x z) hm₁_py
      dsimp only [m₁, m₃] at hd_le
      rw [MedianAlgebra.median_rotate p x z, MedianAlgebra.median_rotate p x y] at hd_le
      exact not_le_of_gt hlt1 hd_le
    have h_m₂_ne_o : m₂ ≠ o := fun heq ↦ by
      have hm₂_px : m₂ ∈ MedianAlgebra.interval p x :=
        MedianAlgebra.interval_subset_of_mem (MedianAlgebra.median_mem_interval p x z)
          (by rw [MedianAlgebra.mem_interval_iff]; exact heq.symm)
      have hd_le := hle_m₃_of_mem hm₂_px (MedianAlgebra.median_mem_interval p y z)
      dsimp only [m₂, m₃] at hd_le
      rw [MedianAlgebra.median_rotate p y z, MedianAlgebra.median_rotate p x y] at hd_le
      exact not_le_of_gt hlt2 hd_le
    have h_m₁_ne_m₂ : m₁ ≠ m₂ := fun heq ↦
      h_m₁_ne_o (by dsimp [o]; rw [← heq, MedianAlgebra.median_self_right])
    have h_c_ne_m₁ : c ≠ m₁ := fun heq ↦
      h_m₂_ne_o (by rw [← hocb, heq, hoab])
    have h_c_ne_m₂ : c ≠ m₂ := fun heq ↦
      h_m₁_ne_o (by rw [← hoca, heq, MedianAlgebra.median_comm_right, hoab])
    have h_c_ne_o : c ≠ o := fun heq ↦
      h_c_ne_m₁ (by rw [← hoca, ← heq, MedianAlgebra.median_self_left])
    have hinj : Function.Injective φ := by
      intro u v huv
      have hφ_eq : φFun u = φFun v := huv
      cases hu0 : u 0 <;> cases hu1 : u 1 <;> cases hv0 : v 0 <;> cases hv1 : v 1 <;>
        simp only [φFun, hu0, hu1, hv0, hv1] at hφ_eq
      all_goals first
        | (ext i
           fin_cases i
           · exact hu0.trans hv0.symm
           · exact hu1.trans hv1.symm)
        | exact absurd hφ_eq h_m₁_ne_o | exact absurd hφ_eq.symm h_m₁_ne_o
        | exact absurd hφ_eq h_m₂_ne_o | exact absurd hφ_eq.symm h_m₂_ne_o
        | exact absurd hφ_eq h_c_ne_o | exact absurd hφ_eq.symm h_c_ne_o
        | exact absurd hφ_eq h_m₁_ne_m₂ | exact absurd hφ_eq.symm h_m₁_ne_m₂
        | exact absurd hφ_eq h_c_ne_m₁ | exact absurd hφ_eq.symm h_c_ne_m₁
        | exact absurd hφ_eq h_c_ne_m₂ | exact absurd hφ_eq.symm h_c_ne_m₂
    exact hrank φ hinj
  obtain ⟨p⟩ := ‹Nonempty X›
  exact isTree_of_isGeodesic_of_isGromovHyperbolicWith_zero hgeo hhyp p
    (fun x y ↦ ⟨d p (MedianAlgebra.median x y p), (hgp x y p).symm⟩)

/-- **Hypothesis-clean rank-1 median tree characterization**: a nonempty geodesic `Λ`-metric space
is a `Λ`-tree if and only if it is a median space whose canonical median algebra has median rank
at most `1`. -/
theorem isTree_iff_isMedianSpace_hasFiniteMedianRank_one
    [Nonempty X] (d : LambdaMetric Λ X) (hgeo : d.IsGeodesic) :
    d.IsTree ↔
      ∃ hm : d.IsMedianSpace, @MedianAlgebra.HasFiniteMedianRank X hm.toMedianAlgebra 1 := by
  constructor
  · intro hd
    refine ⟨hd.isMedianSpace, ?_⟩
    let _ : MedianAlgebra X := hd.isMedianSpace.toMedianAlgebra
    exact hd.hasFiniteMedianRank_one (fun _ _ _ h ↦ hd.isMedianSpace.dist_eq_add_of_median_eq h)
  · rintro ⟨hm, hrank⟩
    let _ : MedianAlgebra X := hm.toMedianAlgebra
    exact isTree_of_isGeodesic_of_medianAlgebra_of_hasFiniteMedianRank_one
      hgeo (fun _ _ _ h ↦ hm.dist_eq_add_of_median_eq h) hrank

end RankOneTree

/-! ### Point Valence in `Λ`-Trees -/

section Valence

variable {Λ X : Type*} [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]
  {d : LambdaMetric Λ X}

/-- Two points `y, z ≠ x` in a `Λ`-tree lie in the same **direction (germ)** from `x`
(`germRel hd x y z`) if the segments `[x, y]` and `[x, z]` share a point `w ≠ x`. -/
@[expose]
def IsTree.germRel (hd : d.IsTree) (x : X) (y z : {y : X // y ≠ x}) : Prop :=
  ∃ w : X, w ≠ x ∧ w ∈ hd.segment x y.1 ∧ w ∈ hd.segment x z.1

/-- Definitional expansion of `TauCeti.LambdaMetric.IsTree.germRel`. -/
theorem IsTree.germRel_def (hd : d.IsTree) (x : X) (y z : {y : X // y ≠ x}) :
    hd.germRel x y z = (∃ w : X, w ≠ x ∧ w ∈ hd.segment x y.1 ∧ w ∈ hd.segment x z.1) :=
  rfl

/-- Germ equivalence `IsTree.germRel hd x` is an equivalence relation on `{y : X // y ≠ x}`. -/
theorem IsTree.germRel_equivalence (hd : d.IsTree) (x : X) : Equivalence (hd.germRel x) where
  refl y := ⟨y.1, y.2, hd.right_mem_segment x y.1, hd.right_mem_segment x y.1⟩
  symm := fun ⟨w, hwx, hwy, hwz⟩ ↦ ⟨w, hwx, hwz, hwy⟩
  trans := by
    intro a b c ⟨w₁, hw₁x, hw₁y, hw₁z⟩ ⟨w₂, hw₂x, hw₂z, hw₂u⟩
    rcases le_total (d x w₁) (d x w₂) with h12 | h21
    · have hw₁_w₂ : w₁ ∈ hd.segment x w₂ := by
        rw [hd.segment_eq_sep (hd.isSegment_segment x b.1) (hd.left_mem_segment x b.1) hw₂z,
          d.refl, uIcc_of_le (d.nonneg x w₂)]
        exact ⟨hw₁z, d.nonneg x w₁, h12⟩
      exact ⟨w₁, hw₁x, hw₁y,
        hd.segment_subset (hd.isSegment_segment x c.1) (hd.left_mem_segment x c.1) hw₂u hw₁_w₂⟩
    · have hw₂_w₁ : w₂ ∈ hd.segment x w₁ := by
        rw [hd.segment_eq_sep (hd.isSegment_segment x b.1) (hd.left_mem_segment x b.1) hw₁z,
          d.refl, uIcc_of_le (d.nonneg x w₁)]
        exact ⟨hw₂z, d.nonneg x w₂, h21⟩
      exact ⟨w₂, hw₂x,
        hd.segment_subset (hd.isSegment_segment x a.1) (hd.left_mem_segment x a.1) hw₁y hw₂_w₁,
        hw₂u⟩

/-- The `Setoid` of directions from `x` in a `Λ`-tree. -/
@[expose]
def IsTree.germSetoid (hd : d.IsTree) (x : X) : Setoid {y : X // y ≠ x} where
  r := hd.germRel x
  iseqv := hd.germRel_equivalence x

/-- The **valence** (degree / branching cardinality) of a point `x` in a `Λ`-tree, defined as
the cardinality of the quotient of `{y : X // y ≠ x}` by initial-segment germ equivalence. -/
@[expose]
noncomputable def IsTree.valence (hd : d.IsTree) (x : X) : Cardinal :=
  Cardinal.mk (Quotient (hd.germSetoid x))

/-- Definitional expansion of `TauCeti.LambdaMetric.IsTree.valence`. -/
theorem IsTree.valence_def (hd : d.IsTree) (x : X) :
    hd.valence x = Cardinal.mk (Quotient (hd.germSetoid x)) :=
  rfl

/-- A `Λ`-tree has constant **valence** `κ` (`HasValence hd κ`) if every point `x : X` has
`hd.valence x = κ`. -/
@[expose]
def IsTree.HasValence (hd : d.IsTree) (κ : Cardinal) : Prop :=
  ∀ x : X, hd.valence x = κ

/-- Definitional expansion of `TauCeti.LambdaMetric.IsTree.HasValence`. -/
theorem IsTree.hasValence_def (hd : d.IsTree) (κ : Cardinal) :
    hd.HasValence κ = (∀ x : X, hd.valence x = κ) :=
  rfl

/-- Characterization of `TauCeti.LambdaMetric.IsTree.HasValence`. -/
@[simp, grind =]
theorem IsTree.hasValence_iff (hd : d.IsTree) {κ : Cardinal} :
    hd.HasValence κ ↔ ∀ x : X, hd.valence x = κ :=
  Iff.rfl

end Valence

/-! ### Domain and Counterexample Witnesses -/

section Witnesses

/-- Positive witness: `(self Λ)` on any linearly ordered abelian group `Λ` is `0`-Gromov
hyperbolic. -/
theorem isGromovHyperbolicWith_zero_self (Λ : Type*) [AddCommGroup Λ] [LinearOrder Λ]
    [IsOrderedAddMonoid Λ] : (self Λ).IsGromovHyperbolicWith 0 :=
  isTree_self.isGromovHyperbolicWith_zero

/-- Negative witness: the `ℓ¹` product `ℤ`-metric `prod (self ℤ) (self ℤ)` on `ℤ × ℤ` is not
`0`-Gromov hyperbolic, since at `(0, 0)` the points `(1, 0)`, `(0, 1)`, `(1, 1)` have Gromov
products `1`, `1`, and `0`. -/
theorem not_isGromovHyperbolicWith_zero_prod_self_int :
    ¬ (prod (self ℤ) (self ℤ)).IsGromovHyperbolicWith 0 := by
  intro hhyp
  set d := prod (self ℤ) (self ℤ)
  have hgp1 : d.gromovProduct (0, 0) (1, 0) (1, 1) = DivisibleHull.coe (1 : ℤ) := by
    rw [eq_comm, d.coe_eq_gromovProduct_iff]; simp [d, prod_apply, self_apply]
  have hgp2 : d.gromovProduct (0, 0) (0, 1) (1, 1) = DivisibleHull.coe (1 : ℤ) := by
    rw [eq_comm, d.coe_eq_gromovProduct_iff]; simp [d, prod_apply, self_apply]
  have hgp3 : d.gromovProduct (0, 0) (1, 0) (0, 1) = 0 := by
    rw [eq_comm, ← coe_zero (Λ := ℤ), d.coe_eq_gromovProduct_iff]; simp [d, prod_apply, self_apply]
  have h4 := hhyp (0, 0) (1, 0) (0, 1) (1, 1)
  rw [hgp1, hgp2, hgp3, min_self, add_zero, ← coe_zero (Λ := ℤ), coe_le_coe_iff] at h4
  omega

end Witnesses

end TauCeti.LambdaMetric
