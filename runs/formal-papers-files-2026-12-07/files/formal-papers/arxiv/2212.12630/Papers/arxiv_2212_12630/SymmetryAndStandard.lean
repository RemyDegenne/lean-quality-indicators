module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lachlan Ge, Yasiru Jayasooriya, Alex Qiu, Michael Sun, Victor Yuan, "Study of Exoo's lower bound
for Ramsey number R(5,5)", arXiv:2212.12630 (2022), https://arxiv.org/abs/2212.12630. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Nat.Dist
public import Papers.arxiv_2212_12630.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Abel

/-!
# Difference Criterion, Edge Reflection Symmetry, and Standard $K_5$ Reduction

This module formalizes Section 2 and the standard $K_5$ pigeonhole reduction of `arXiv:2212.12630`:
- **Difference criterion**: characterizing blue and red edges of $\mathrm{Cyclic}(43)$ via
  `Nat.dist a.val b.val ∈ blueDiffs`, together with sufficient conditions for blue and red
  adjacency in $\mathrm{Exoo}(43)$ and $\mathrm{Exoo}(42)$.
- **Edge reflection symmetry**: properties of vertex reflection `edgeSymm a b u = a + b - u` across
  an edge `(a, b)`, symmetric vertex pairs `AreSymmetricAbout a b u v`, symmetric vertex sets
  `AreSetsSymmetricAbout a b U V`, and preservation of cyclic distance and $\mathrm{Cyclic}(43)$
  edge colours.
- **Common blue neighbours of consecutive vertices**: proof that `a` and `a + 1` share exactly 8
  common blue neighbours in $\mathrm{Cyclic}(43)$, splitting into two 4-element sets symmetric
  about `(a, a + 1)`.
- **Standard $K_5$ reduction**: proof by the pigeonhole principle that every 5-clique in a
  translation-invariant graph on `ZMod 43` translates to a standard 5-clique.
-/

public section

namespace Papers.arxiv_2212_12630

/-! ### 1. Difference Criterion for Adjacency -/

section DifferenceCriterion

private lemma cyclicDist_eq_min_dist_nat (a b : ZMod 43) :
    ZMod.cyclicDist a b = min (Nat.dist a.val b.val) (43 - Nat.dist a.val b.val) := by
  rw [ZMod.cyclicDist_eq_min_val]
  by_cases hab : a = b
  · subst hab
    simp [Nat.dist_self]
  · rcases le_total a.val b.val with hle | hle
    · have hd : Nat.dist a.val b.val = b.val - a.val := Nat.dist_eq_sub_of_le hle
      have hba : (b - a).val = b.val - a.val := ZMod.val_sub hle
      have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      have hab_val : (a - b).val = 43 - (b.val - a.val) := by
        rw [← neg_sub, ZMod.neg_val]
        simp only [hba_ne, ↓reduceIte, hba]
      rw [hab_val, hba, hd, min_comm]
    · have hd : Nat.dist a.val b.val = a.val - b.val := by
        rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hle]
      have hab_val : (a - b).val = a.val - b.val := ZMod.val_sub hle
      have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
      have hba : (b - a).val = 43 - (a.val - b.val) := by
        rw [← neg_sub, ZMod.neg_val]
        simp only [hab_ne, ↓reduceIte, hab_val]
      rw [hab_val, hba, hd]

private lemma dist_val_lt_43 (a b : ZMod 43) : Nat.dist a.val b.val < 43 := by
  have ha : a.val < 43 := ZMod.val_lt a
  have hb : b.val < 43 := ZMod.val_lt b
  rw [Nat.dist]
  omega

private lemma min_mem_blueLengths_iff_mem_blueDiffs {d : ℕ} (hd : d < 43) :
    min d (43 - d) ∈ blueLengths ↔ d ∈ blueDiffs := by
  have hall : ∀ k : Fin 43, min k.1 (43 - k.1) ∈ blueLengths ↔ k.1 ∈ blueDiffs := by
    decide
  exact hall ⟨d, hd⟩

private lemma cyclicDist_of_mem_colorChangeEdges {a b : ZMod 43}
    (h : s(a, b) ∈ colorChangeEdges) : ZMod.cyclicDist a b = 1 ∨ ZMod.cyclicDist a b = 21 := by
  rw [colorChangeEdges_def, Finset.mem_insert, Finset.mem_image] at h
  rcases h with h11 | ⟨c, _, hceq⟩
  · right
    rw [Sym2.eq_iff] at h11
    rcases h11 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · left
    rw [Sym2.eq_iff] at hceq
    have hconsec : ∀ x : ZMod 43, ZMod.cyclicDist x (x + 1) = 1 := by
      intro x
      have ht := ZMod.cyclicDist_add_right (0 : ZMod 43) 1 x
      rw [zero_add, add_comm 1 x] at ht
      rw [ht]
      decide
    rcases hceq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hconsec c
    · rw [ZMod.cyclicDist_comm]
      exact hconsec c

/-- An edge `(a, b)` is blue in $\mathrm{Cyclic}(43)$ iff `Nat.dist a.val b.val ∈ blueDiffs`. -/
theorem cyclic43Blue_adj_iff_dist_nat (a b : ZMod 43) :
    cyclic43Blue.Adj a b ↔ Nat.dist a.val b.val ∈ blueDiffs := by
  rw [cyclic43Blue_adj_iff, cyclicDist_eq_min_dist_nat]
  exact min_mem_blueLengths_iff_mem_blueDiffs (dist_val_lt_43 a b)

/-- An edge `(a, b)` is red in $\mathrm{Cyclic}(43)$ iff `a ≠ b` and
`Nat.dist a.val b.val ∉ blueDiffs`. -/
theorem cyclic43Red_adj_iff_dist_nat (a b : ZMod 43) :
    cyclic43Red.Adj a b ↔ a ≠ b ∧ Nat.dist a.val b.val ∉ blueDiffs := by
  rw [cyclic43Red_adj_iff, ← cyclic43Blue_adj_iff_dist_nat, cyclic43Blue_adj_iff]
  by_cases hab : a = b
  · subst hab
    rw [ZMod.cyclicDist_self, redLengths_def]
    exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd rfl h.1⟩
  · have hpos : 0 < ZMod.cyclicDist a b := (ZMod.cyclicDist_pos_iff a b).mpr hab
    have hle : ZMod.cyclicDist a b ≤ 21 := ZMod.cyclicDist_le_half a b
    have hlt : ZMod.cyclicDist a b < 22 := by omega
    have hall : ∀ k : Fin 22, 0 < k.1 → (k.1 ∈ redLengths ↔ k.1 ∉ blueLengths) := by
      decide
    exact ⟨fun hr ↦ ⟨hab, (hall ⟨ZMod.cyclicDist a b, hlt⟩ hpos).mp hr⟩,
      fun ⟨_, hnb⟩ ↦ (hall ⟨ZMod.cyclicDist a b, hlt⟩ hpos).mpr hnb⟩

/-- Any pair of vertices whose natural-number distance lies in `blueDiffs` is adjacent in
`exoo43Blue`. -/
theorem exoo43Blue_adj_of_dist_nat {a b : ZMod 43} (h : Nat.dist a.val b.val ∈ blueDiffs) :
    exoo43Blue.Adj a b :=
  (exoo43Blue_adj_iff a b).mpr (Or.inl ((cyclic43Blue_adj_iff_dist_nat a b).mpr h))

/-- Distinct vertices `a, b : ZMod 43` whose natural-number distance lies outside `blueDiffs` and
outside `{1, 21, 22, 42}` are adjacent in `exoo43Red`. -/
theorem exoo43Red_adj_of_dist_nat {a b : ZMod 43} (hne : a ≠ b)
    (hblue : Nat.dist a.val b.val ∉ blueDiffs)
    (hchange : Nat.dist a.val b.val ∉ ({1, 21, 22, 42} : Finset ℕ)) :
    exoo43Red.Adj a b := by
  rw [exoo43Red_adj_iff]
  refine ⟨(cyclic43Red_adj_iff_dist_nat a b).mpr ⟨hne, hblue⟩, fun hce ↦ ?_⟩
  have hdist := cyclicDist_of_mem_colorChangeEdges hce
  rw [cyclicDist_eq_min_dist_nat] at hdist
  have hlt : Nat.dist a.val b.val < 43 := dist_val_lt_43 a b
  apply hchange
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Any pair of vertices of $\mathrm{Exoo}(42)$ whose natural-number distance lies in `blueDiffs`
is adjacent in `exoo42Blue`. -/
theorem exoo42Blue_adj_of_dist_nat {a b : { v : ZMod 43 // v ≠ 0 }}
    (h : Nat.dist a.1.val b.1.val ∈ blueDiffs) : exoo42Blue.Adj a b :=
  (exoo42Blue_adj_iff a b).mpr (exoo43Blue_adj_of_dist_nat h)

/-- Distinct vertices of $\mathrm{Exoo}(42)$ whose natural-number distance lies outside `blueDiffs`
and outside `{1, 21, 22, 42}` are adjacent in `exoo42Red`. -/
theorem exoo42Red_adj_of_dist_nat {a b : { v : ZMod 43 // v ≠ 0 }} (hne : a ≠ b)
    (hblue : Nat.dist a.1.val b.1.val ∉ blueDiffs)
    (hchange : Nat.dist a.1.val b.1.val ∉ ({1, 21, 22, 42} : Finset ℕ)) :
    exoo42Red.Adj a b :=
  (exoo42Red_adj_iff a b).mpr
    (exoo43Red_adj_of_dist_nat (fun h ↦ hne (Subtype.ext h)) hblue hchange)

end DifferenceCriterion

/-! ### 2. Edge Reflection Symmetry -/

section EdgeSymmetry

/-- Reflecting twice across the edge `(a, b)` returns the original vertex. -/
@[simp]
theorem edgeSymm_edgeSymm (a b u : ZMod 43) : edgeSymm a b (edgeSymm a b u) = u := by
  simp only [edgeSymm_def]
  abel

/-- Reflection across `(a, b)` is an involution on `ZMod 43`. -/
theorem edgeSymm_involutive (a b : ZMod 43) : Function.Involutive (edgeSymm a b) :=
  edgeSymm_edgeSymm a b

/-- Reflection across `(a, b)` is injective on `ZMod 43`. -/
theorem edgeSymm_injective (a b : ZMod 43) : Function.Injective (edgeSymm a b) :=
  (edgeSymm_involutive a b).injective

/-- Two vertices `u` and `v` are symmetric about `(a, b)` iff `v = edgeSymm a b u`. -/
theorem areSymmetricAbout_iff_eq_edgeSymm (a b u v : ZMod 43) :
    AreSymmetricAbout a b u v ↔ v = edgeSymm a b u := by
  rw [areSymmetricAbout_def, edgeSymm_def]
  constructor
  · intro h
    calc v = (v - b) + b := by abel
      _ = (a - u) + b := by rw [← h]
      _ = a + b - u := by abel
  · intro h
    rw [h]
    abel

/-- Symmetry of two vertices with respect to an edge `(a, b)` is symmetric in `u` and `v`. -/
theorem areSymmetricAbout_comm (a b u v : ZMod 43) :
    AreSymmetricAbout a b u v ↔ AreSymmetricAbout a b v u := by
  rw [areSymmetricAbout_iff_eq_edgeSymm, areSymmetricAbout_iff_eq_edgeSymm]
  constructor
  · rintro rfl
    exact (edgeSymm_edgeSymm a b u).symm
  · rintro rfl
    exact (edgeSymm_edgeSymm a b v).symm

/-- Two finite vertex sets `U` and `V` are symmetric about `(a, b)` iff there is a bijection
between `U` and `V` pairing each vertex with its symmetric counterpart about `(a, b)`. -/
theorem areSetsSymmetricAbout_iff_bijection (a b : ZMod 43) (U V : Finset (ZMod 43)) :
    AreSetsSymmetricAbout a b U V ↔
      ∃ f : { u // u ∈ U } ≃ { v // v ∈ V }, ∀ u, AreSymmetricAbout a b u.1 (f u).1 := by
  rw [areSetsSymmetricAbout_def]
  constructor
  · intro hUV
    refine ⟨⟨fun u ↦ ⟨edgeSymm a b u.1, hUV ▸ Finset.mem_image_of_mem _ u.2⟩,
      fun v ↦ ⟨edgeSymm a b v.1, ?_⟩, ?_, ?_⟩, ?_⟩
    · have hv : v.1 ∈ U.image (edgeSymm a b) := hUV.symm ▸ v.2
      rcases Finset.mem_image.mp hv with ⟨u, hu, hu_eq⟩
      rw [← hu_eq, edgeSymm_edgeSymm]
      exact hu
    · intro u
      ext
      exact edgeSymm_edgeSymm a b u.1
    · intro v
      ext
      exact edgeSymm_edgeSymm a b v.1
    · intro u
      exact (areSymmetricAbout_iff_eq_edgeSymm a b u.1 (edgeSymm a b u.1)).mpr rfl
  · rintro ⟨f, hf⟩
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hfu : (f ⟨u, hu⟩).1 = edgeSymm a b u :=
        (areSymmetricAbout_iff_eq_edgeSymm a b u (f ⟨u, hu⟩).1).mp (hf ⟨u, hu⟩)
      rw [← hfu]
      exact (f ⟨u, hu⟩).2
    · intro hx
      let u := f.symm ⟨x, hx⟩
      refine ⟨u.1, u.2, ?_⟩
      have hfu : (f u).1 = edgeSymm a b u.1 :=
        (areSymmetricAbout_iff_eq_edgeSymm a b u.1 (f u).1).mp (hf u)
      have hfx : (f u).1 = x := by simp [u]
      exact hfu.symm.trans hfx

/-- Reflection across `(a, b)` preserves cyclic distance on `ZMod 43`. -/
@[simp]
theorem cyclicDist_edgeSymm (a b u v : ZMod 43) :
    ZMod.cyclicDist (edgeSymm a b u) (edgeSymm a b v) = ZMod.cyclicDist u v := by
  rw [edgeSymm_def, edgeSymm_def]
  have h1 : a + b - u = -u + (a + b) := by abel
  have h2 : a + b - v = -v + (a + b) := by abel
  rw [h1, h2, ZMod.cyclicDist_add_right, ZMod.cyclicDist_neg_neg]

/-- Reflection across `(a, b)` preserves red-adjacency in `cyclic43Red`. -/
@[simp]
theorem cyclic43Red_adj_edgeSymm (a b u v : ZMod 43) :
    cyclic43Red.Adj (edgeSymm a b u) (edgeSymm a b v) ↔ cyclic43Red.Adj u v := by
  rw [cyclic43Red_adj_iff, cyclic43Red_adj_iff, cyclicDist_edgeSymm]

/-- Reflection across `(a, b)` preserves blue-adjacency in `cyclic43Blue`. -/
@[simp]
theorem cyclic43Blue_adj_edgeSymm (a b u v : ZMod 43) :
    cyclic43Blue.Adj (edgeSymm a b u) (edgeSymm a b v) ↔ cyclic43Blue.Adj u v := by
  rw [cyclic43Blue_adj_iff, cyclic43Blue_adj_iff, cyclicDist_edgeSymm]

private lemma cyclicDist_of_areSymmetricAbout {a b x y : ZMod 43}
    (h : AreSymmetricAbout a b x y) :
    ZMod.cyclicDist x a = ZMod.cyclicDist y b ∧ ZMod.cyclicDist x b = ZMod.cyclicDist y a := by
  rw [areSymmetricAbout_def] at h
  have hxa : x - a = -(y - b) := by rw [← h]; abel
  have hxb : x - b = a - y := by
    calc x - b = -(a - x) + (a - b) := by abel
      _ = -(y - b) + (a - b) := by rw [h]
      _ = a - y := by abel
  have hxb' : x - b = -(y - a) := by rw [hxb]; abel
  exact ⟨(ZMod.cyclicDist_eq_iff_sub_eq_or_neg x a y b).mpr (Or.inr hxa),
    (ZMod.cyclicDist_eq_iff_sub_eq_or_neg x b y a).mpr (Or.inr hxb')⟩

/-- If `x` and `y` are symmetric about `(a, b)`, then `(x, a)` has the same red-adjacency as
`(y, b)` and `(x, b)` has the same red-adjacency as `(y, a)` in `cyclic43Red`. -/
theorem cyclic43Red_adj_of_areSymmetricAbout {a b x y : ZMod 43}
    (h : AreSymmetricAbout a b x y) :
    (cyclic43Red.Adj x a ↔ cyclic43Red.Adj y b) ∧
      (cyclic43Red.Adj x b ↔ cyclic43Red.Adj y a) := by
  have ⟨h1, h2⟩ := cyclicDist_of_areSymmetricAbout h
  simp only [cyclic43Red_adj_iff, h1, h2, and_self]

/-- If `x` and `y` are symmetric about `(a, b)`, then `(x, a)` has the same blue-adjacency as
`(y, b)` and `(x, b)` has the same blue-adjacency as `(y, a)` in `cyclic43Blue`. -/
theorem cyclic43Blue_adj_of_areSymmetricAbout {a b x y : ZMod 43}
    (h : AreSymmetricAbout a b x y) :
    (cyclic43Blue.Adj x a ↔ cyclic43Blue.Adj y b) ∧
      (cyclic43Blue.Adj x b ↔ cyclic43Blue.Adj y a) := by
  have ⟨h1, h2⟩ := cyclicDist_of_areSymmetricAbout h
  simp only [cyclic43Blue_adj_iff, h1, h2, and_self]

end EdgeSymmetry

/-! ### 3. Common Blue Neighbours of Consecutive Vertices -/

section CommonBlueNeighborsConsec

private lemma cyclic43Blue_adj_add_right (a b c : ZMod 43) :
    cyclic43Blue.Adj (a + c) (b + c) ↔ cyclic43Blue.Adj a b := by
  rw [cyclic43Blue_adj_iff, cyclic43Blue_adj_iff, ZMod.cyclicDist_add_right]

private lemma commonBlueNeighborsConsec_eq_image (a : ZMod 43) :
    commonBlueNeighborsConsec a = (commonBlueNeighborsConsec 0).image (· + a) := by
  ext x
  simp only [commonBlueNeighborsConsec_def, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0 + 4, by simp, by abel⟩
    · exact ⟨0 + 5, by simp, by abel⟩
    · exact ⟨0 + 6, by simp, by abel⟩
    · exact ⟨0 + 9, by simp, by abel⟩
    · exact ⟨0 - 8, by simp, by abel⟩
    · exact ⟨0 - 5, by simp, by abel⟩
    · exact ⟨0 - 4, by simp, by abel⟩
    · exact ⟨0 - 3, by simp, by abel⟩
  · rintro ⟨y, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inl (by abel)
    · exact Or.inr (Or.inl (by abel))
    · exact Or.inr (Or.inr (Or.inl (by abel)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by abel))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by abel)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by abel))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by abel)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by abel)))))))

/-- The common blue neighbours of `a` and `a + 1` in $\mathrm{Cyclic}(43)$ are precisely
`commonBlueNeighborsConsec a`. -/
theorem filter_cyclic43Blue_consec (a : ZMod 43) :
    Finset.univ.filter (fun b ↦ cyclic43Blue.Adj a b ∧ cyclic43Blue.Adj (a + 1) b) =
      commonBlueNeighborsConsec a := by
  have hzero :
      Finset.univ.filter (fun b : ZMod 43 ↦ cyclic43Blue.Adj 0 b ∧ cyclic43Blue.Adj 1 b) =
        commonBlueNeighborsConsec 0 := by
    decide
  ext b
  rw [Finset.mem_filter, commonBlueNeighborsConsec_eq_image, Finset.mem_image]
  have h1 : cyclic43Blue.Adj a b ↔ cyclic43Blue.Adj 0 (b - a) := by
    have := cyclic43Blue_adj_add_right a b (-a)
    simpa [sub_eq_add_neg] using this.symm
  have h2 : cyclic43Blue.Adj (a + 1) b ↔ cyclic43Blue.Adj 1 (b - a) := by
    have := cyclic43Blue_adj_add_right (a + 1) b (-a)
    have hleft : a + 1 + -a = 1 := by abel
    rw [hleft, ← sub_eq_add_neg] at this
    exact this.symm
  have hmem0 : (cyclic43Blue.Adj 0 (b - a) ∧ cyclic43Blue.Adj 1 (b - a)) ↔
      b - a ∈ commonBlueNeighborsConsec 0 := by
    have := Finset.ext_iff.mp hzero (b - a)
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
  simp only [Finset.mem_univ, true_and]
  rw [h1, h2, hmem0]
  constructor
  · intro hb
    exact ⟨b - a, hb, sub_add_cancel b a⟩
  · rintro ⟨y, hy, rfl⟩
    simpa using hy

/-- Every consecutive pair `(a, a + 1)` has exactly 8 common blue neighbours in
$\mathrm{Cyclic}(43)$. -/
theorem card_commonBlueNeighborsConsec (a : ZMod 43) : (commonBlueNeighborsConsec a).card = 8 := by
  rw [commonBlueNeighborsConsec_eq_image, Finset.card_image_of_injective _ (add_left_injective a)]
  decide

/-- The eight common blue neighbours of `a` and `a + 1` split into two 4-element sets symmetric
about the edge `(a, a + 1)`. -/
theorem areSetsSymmetricAbout_commonBlueNeighborsConsec (a : ZMod 43) :
    AreSetsSymmetricAbout a (a + 1) {a + 4, a + 5, a + 6, a + 9}
      {a - 8, a - 5, a - 4, a - 3} := by
  rw [areSetsSymmetricAbout_def]
  ext x
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, edgeSymm_def]
  constructor
  · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (by abel)))
    · exact Or.inr (Or.inr (Or.inl (by abel)))
    · exact Or.inr (Or.inl (by abel))
    · exact Or.inl (by abel)
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨a + 9, by simp, by abel⟩
    · exact ⟨a + 6, by simp, by abel⟩
    · exact ⟨a + 5, by simp, by abel⟩
    · exact ⟨a + 4, by simp, by abel⟩

end CommonBlueNeighborsConsec

/-! ### 4. Standard $K_5$ Pigeonhole Reduction -/

section StandardClique

private lemma exists_pair_cyclicDist_le_8 {s : Finset (ZMod 43)} (hs : s.card = 5) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ ZMod.cyclicDist x y ≤ 8 := by
  let vals : Finset ℕ := s.image ZMod.val
  have hvals : vals.card = 5 := by
    rw [Finset.card_image_of_injective _ (ZMod.val_injective 43), hs]
  let e : Fin 5 ↪o ℕ := vals.orderEmbOfFin hvals
  have hmem : ∀ i : Fin 5, ∃ x ∈ s, x.val = e i := by
    intro i
    have hi : e i ∈ vals := vals.orderEmbOfFin_mem hvals i
    exact Finset.mem_image.mp hi
  obtain ⟨x0, hx0, h0⟩ := hmem 0
  obtain ⟨x1, hx1, h1⟩ := hmem 1
  obtain ⟨x2, hx2, h2⟩ := hmem 2
  obtain ⟨x3, hx3, h3⟩ := hmem 3
  obtain ⟨x4, hx4, h4⟩ := hmem 4
  have h01 : x0.val < x1.val := by rw [h0, h1]; exact e.strictMono (by decide)
  have h12 : x1.val < x2.val := by rw [h1, h2]; exact e.strictMono (by decide)
  have h23 : x2.val < x3.val := by rw [h2, h3]; exact e.strictMono (by decide)
  have h34 : x3.val < x4.val := by rw [h3, h4]; exact e.strictMono (by decide)
  have h4lt : x4.val < 43 := ZMod.val_lt x4
  have hgap :
      x1.val - x0.val ≤ 8 ∨ x2.val - x1.val ≤ 8 ∨ x3.val - x2.val ≤ 8 ∨
        x4.val - x3.val ≤ 8 ∨ 43 + x0.val - x4.val ≤ 8 := by
    omega
  have hstep : ∀ {a b : ZMod 43}, a.val < b.val → b.val - a.val ≤ 8 →
      a ≠ b ∧ ZMod.cyclicDist a b ≤ 8 := by
    intro a b hlt hle
    refine ⟨fun h ↦ by subst h; omega, ?_⟩
    rw [ZMod.cyclicDist_eq_min_val, ZMod.val_sub (le_of_lt hlt)]
    exact le_trans (min_le_right _ _) hle
  rcases hgap with g0 | g1 | g2 | g3 | g4
  · exact ⟨x0, hx0, x1, hx1, hstep h01 g0⟩
  · exact ⟨x1, hx1, x2, hx2, hstep h12 g1⟩
  · exact ⟨x2, hx2, x3, hx3, hstep h23 g2⟩
  · exact ⟨x3, hx3, x4, hx4, hstep h34 g3⟩
  · refine ⟨x4, hx4, x0, hx0, fun h ↦ by subst h; omega, ?_⟩
    have h04 : x0.val < x4.val := by omega
    have h40_val : (x4 - x0).val = x4.val - x0.val := ZMod.val_sub (le_of_lt h04)
    have h40_ne : x4 - x0 ≠ 0 := by
      intro h
      have := sub_eq_zero.mp h
      subst this
      omega
    have h04_val : (x0 - x4).val = 43 - (x4.val - x0.val) := by
      rw [← neg_sub, ZMod.neg_val]
      simp only [h40_ne, ↓reduceIte, h40_val]
    rw [ZMod.cyclicDist_eq_min_val, h04_val]
    have hle : 43 - (x4.val - x0.val) ≤ 8 := by omega
    exact le_trans (min_le_right _ _) hle

/-- In any translation-invariant graph on `ZMod 43`, every 5-clique can be translated to a
standard 5-clique. -/
theorem exists_standard_of_isNClique_five {G : SimpleGraph (ZMod 43)}
    (htrans : ∀ x y d, G.Adj (x + d) (y + d) ↔ G.Adj x y)
    {s : Finset (ZMod 43)} (hs : G.IsNClique 5 s) :
    ∃ d : ZMod 43, IsStandardClique G (s.image (· + d)) := by
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀, hle8⟩ := exists_pair_cyclicDist_le_8 hs.2
  let P : Finset (ZMod 43 × ZMod 43) := (s ×ˢ s).filter fun p ↦ p.1 ≠ p.2
  have hP : P.Nonempty := ⟨(x₀, y₀), Finset.mem_filter.mpr ⟨Finset.mk_mem_product hx₀ hy₀, hxy₀⟩⟩
  obtain ⟨⟨u, v⟩, huvP, hmin⟩ := Finset.exists_min_image P (fun p ↦ ZMod.cyclicDist p.1 p.2) hP
  rcases Finset.mem_filter.mp huvP with ⟨huvS, huv_ne⟩
  rcases Finset.mem_product.mp huvS with ⟨hu, hv⟩
  have hm_le8 : ZMod.cyclicDist u v ≤ 8 := by
    have h0P : (x₀, y₀) ∈ P := Finset.mem_filter.mpr ⟨Finset.mk_mem_product hx₀ hy₀, hxy₀⟩
    exact le_trans (hmin (x₀, y₀) h0P) hle8
  have hm_pos : 1 ≤ ZMod.cyclicDist u v :=
    Nat.succ_le_of_lt ((ZMod.cyclicDist_pos_iff u v).mpr huv_ne)
  have hbuild : ∀ p q : ZMod 43, p ∈ s → q ∈ s → (q - p).val = ZMod.cyclicDist u v →
      IsStandardClique G (s.image (· + (1 - p))) := by
    intro p q hp hq hqp
    set d : ZMod 43 := 1 - p
    have hsub : q + d - 1 = q - p := by simp only [d]; abel
    refine ⟨⟨?_, ?_⟩, ?_, q + d, Finset.mem_image_of_mem _ hq, ?_, ?_, ?_⟩
    · intro a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
      have hne' : a' ≠ b' := fun h ↦ hab (congrArg (· + d) h)
      exact (htrans a' b' d).mpr (hs.1 ha' hb' hne')
    · rw [Finset.card_image_of_injective _ (add_left_injective d)]
      exact hs.2
    · exact Finset.mem_image.mpr ⟨p, hp, by simp [d]⟩
    · rw [hsub, hqp]
      exact hm_pos
    · rw [hsub, hqp]
      exact hm_le8
    · intro a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
      have hne' : a' ≠ b' := fun h ↦ hab (congrArg (· + d) h)
      rw [hsub, hqp, ZMod.cyclicDist_add_right]
      exact hmin (a', b') (Finset.mem_filter.mpr ⟨Finset.mk_mem_product ha' hb', hne'⟩)
  rw [ZMod.cyclicDist_eq_min_val] at *
  rcases min_cases (u - v).val (v - u).val with ⟨h, _⟩ | ⟨h, _⟩
  · exact ⟨1 - v, hbuild v u hv hu h.symm⟩
  · exact ⟨1 - u, hbuild u v hu hv h.symm⟩

end StandardClique

end Papers.arxiv_2212_12630
