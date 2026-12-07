module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samvel Kh. Darbinyan, Gregory Z. Gutin, "On
   d-panconnected tournaments with large semidegrees", arXiv:2112.08807 (v2),
   https://arxiv.org/abs/2112.08807, DOI: https://doi.org/10.1016/j.disc.2022.112931. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08807.BoundaryClaims

/-!
# Section 4 Prefix-Dominance Regime: Sets `B` and `M` (Claims 5–9)

This module formalizes the first part of Case I of Section 4 (L551–660 of
`main.tex`) of Darbinyan and Gutin (`arXiv:2112.08807v2`) under
standard Lean axioms. Assuming the Section 4 path-non-extension setup together with the Case I
dominance hypothesis `x r → {x 1, ..., x (α - 1)}` (`hCaseI`), we establish:

1. **Terminal indegree along `[α, r - 2]`** (`card_inNeighborFinset_xr_caseI`,
   `card_filter_in_xr_caseI`): at least `n - #S - 2 ≥ 2` indices `j ∈ [α, r - 2]` satisfy
   `T.Adj (x j) (x r)`.
2. **Structure and size bounds for `B = sectionFourB T S x r`** (`claim_5`, `claim_5_finset`,
   `claim_6`, `three_le_alpha_of_caseI`, `claim_7` — `main.tex` Claims 5–7, L555–618):
   `B ≠ {x 1, ..., x (α - 1)}`, `B.Nonempty`, `3 ≤ α` (hence `A → x 3`), and
   `2 * n - 2 * #S - α - 3 ≤ #B`.
3. **Suffix bridge set `M = sectionFourM T S x r`** (`sectionFourM`, `proposition_2`, `claim_8`,
   `claim_8_finset`, `claim_9`, `sectionFourM_nonempty` — `main.tex` Proposition 2 and Claims 8–9,
   L623–660): `x j ∈ M` implies `¬ T.Adj (x (j - 1)) (x r)` (valid without `hCaseI`),
   `M ≠ {x (α + 2), ..., x (r - 1)}`, `2 * n - 2 * #S - α - 3 ≤ 2 * #M`, and `M.Nonempty`.

## Main declarations

- `Papers.arxiv_2112_08807.card_inNeighborFinset_xr_caseI`,
  `Papers.arxiv_2112_08807.card_filter_in_xr_caseI`
- `Papers.arxiv_2112_08807.claim_5`, `Papers.arxiv_2112_08807.claim_5_finset`,
  `Papers.arxiv_2112_08807.claim_6`, `Papers.arxiv_2112_08807.three_le_alpha_of_caseI`,
  `Papers.arxiv_2112_08807.claim_7`
- `Papers.arxiv_2112_08807.sectionFourM`, `Papers.arxiv_2112_08807.mem_sectionFourM_iff`,
  `Papers.arxiv_2112_08807.x_mem_sectionFourM_iff`,
  `Papers.arxiv_2112_08807.sectionFourM_subset_image_Icc`
- `Papers.arxiv_2112_08807.proposition_2`, `Papers.arxiv_2112_08807.claim_8`,
  `Papers.arxiv_2112_08807.claim_8_finset`, `Papers.arxiv_2112_08807.claim_9`,
  `Papers.arxiv_2112_08807.sectionFourM_nonempty`

## Source correspondence & errata

- `main.tex` (Section 4, Case I, L551–660). No mathematical errata
  occur in this range; see `README.md#formalization-notes` for paper-wide notes.
-/

public section

namespace Papers.arxiv_2112_08807

open Digraph Finset Function

/-! ### Section 1: Internal Arithmetic, Disjointness, and Degree Helpers -/

section Helpers
variable {V : Type*}

private lemma hnS_bounds {S : Finset V} {n : ℕ}
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) :
    2 * #S + 2 ≤ n ∧ 4 ≤ n - #S ∧ (2 * #S + 2 = n → 6 ≤ n ∧ 2 ≤ #S) := by
  rcases hnS with ⟨_, hS⟩ | ⟨rfl, rfl⟩
  · exact ⟨hS, by omega, fun _ ↦ ⟨by omega, by omega⟩⟩
  · simp

private lemma regular_degrees [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament) {n : ℕ}
    (hcard : Fintype.card V = 2 * n + 1) (v : V) :
    T.inDegree v = n ∧ T.outDegree v = n := by
  have : Nonempty V := ⟨v⟩
  obtain ⟨n', hc', hd'⟩ := hreg.exists_card_eq_two_mul_add_one
  obtain rfl : n' = n := by omega
  exact hd' v

private lemma adj_path_of_not_adj {T : Digraph V} (hT : T.IsTournament) {x : ℕ → V} {r i j : ℕ}
    (hinj : Set.InjOn x (Set.Icc 0 r)) (hi : i ≤ r) (hj : j ≤ r) (hne : i ≠ j)
    (hnot : ¬ T.Adj (x j) (x i)) : T.Adj (x i) (x j) :=
  (hT.adj_iff_not_adj fun h ↦ hne (hinj ⟨Nat.zero_le _, hi⟩ ⟨Nat.zero_le _, hj⟩ h)).mpr hnot

private lemma card_image_Icc_of_injOn [DecidableEq V] {x : ℕ → V} {r : ℕ} (a b : ℕ)
    (hinj : Set.InjOn x (Set.Icc 0 r)) (hbr : b ≤ r) :
    #((Finset.Icc a b).image x) = b + 1 - a := by
  rw [Finset.card_image_of_injOn (hinj.mono fun j hj ↦ by
    simp only [Finset.coe_Icc, Set.mem_Icc] at hj ⊢; omega), Nat.card_Icc]

private lemma disjoint_pathComplement_image_Icc [Fintype V] [DecidableEq V]
    (S : Finset V) (x : ℕ → V) (r a b : ℕ) (hbr : b ≤ r) :
    Disjoint (pathComplement S x r) ((Finset.Icc a b).image x) :=
  Finset.disjoint_right.mpr fun _ hw hwA ↦ by
    rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
    exact (mem_pathComplement.mp hwA).2 i ((Finset.mem_Icc.mp hi).2.trans hbr) rfl

private lemma disjoint_image_Icc_of_lt [DecidableEq V] {x : ℕ → V} {r : ℕ}
    (hinj : Set.InjOn x (Set.Icc 0 r)) {a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ < a₂) (hb₂ : b₂ ≤ r) :
    Disjoint ((Finset.Icc a₁ b₁).image x) ((Finset.Icc a₂ b₂).image x) :=
  Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ by
    rcases Finset.mem_image.mp hv₁ with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨j, hj, heq⟩
    have hi_le : i ≤ b₁ := (Finset.mem_Icc.mp hi).2
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    have hij := hinj ⟨Nat.zero_le i, by omega⟩ ⟨Nat.zero_le j, hj2.trans hb₂⟩ heq.symm
    omega

private lemma mem_pathComplement_or_exists_eq [Fintype V] [DecidableEq V] {S : Finset V}
    (x : ℕ → V) (r : ℕ) {w : V} (hw : w ∈ Finset.univ \ S) :
    w ∈ pathComplement S x r ∨ ∃ i ≤ r, w = x i := by
  by_cases h : ∃ i ≤ r, w = x i
  · exact .inr h
  · push Not at h; exact .inl (mem_pathComplement.mpr ⟨(Finset.mem_sdiff.mp hw).2, h⟩)

private lemma add_inNeighbor_le_of_dominates [Fintype V] {T : Digraph V}
    (hreg : T.IsRegularTournament) {n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (v : V) (B C : Finset V) (hdisj : Disjoint B C) (hdom : ∀ b ∈ B, T.Adj b v) :
    #B + #(inNeighborFinset T v C) ≤ n := by
  have := card_le_inNeighborFinset_of_dominates (Finset.Subset.refl B) hdom
  have := card_inNeighborFinset_add_le_inDegree (D := T) (x := v) hdisj
  have := (regular_degrees hreg hcard v).1
  omega

private lemma add_outNeighbor_le_of_dominates [Fintype V] {T : Digraph V}
    (hreg : T.IsRegularTournament) {n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (v : V) (B C : Finset V) (hdisj : Disjoint B C) (hdom : ∀ b ∈ B, T.Adj v b) :
    #B + #(outNeighborFinset T v C) ≤ n := by
  have := card_le_outNeighborFinset_of_dominates (Finset.Subset.refl B) hdom
  have := card_outNeighborFinset_add_le_outDegree (D := T) (x := v) hdisj
  have := (regular_degrees hreg hcard v).2
  omega

private lemma card_inNeighborFinset_image_Icc [DecidableEq V] {D : Digraph V} {x : ℕ → V}
    {r a b : ℕ} (hinj : Set.InjOn x (Set.Icc 0 r)) (hbr : b ≤ r) (v : V)
    [DecidablePred fun i ↦ D.Adj (x i) v] :
    #(inNeighborFinset D v ((Finset.Icc a b).image x)) =
      #((Finset.Icc a b).filter fun i ↦ D.Adj (x i) v) := by
  symm
  refine Finset.card_bij (fun i _ ↦ x i)
    (fun i hi ↦ mem_inNeighborFinset.mpr
      ⟨Finset.mem_image.mpr ⟨i, (Finset.mem_filter.mp hi).1, rfl⟩, (Finset.mem_filter.mp hi).2⟩)
    (fun i₁ hi₁ i₂ hi₂ heq ↦ hinj
      ⟨Nat.zero_le _, (Finset.mem_Icc.mp (Finset.mem_filter.mp hi₁).1).2.trans hbr⟩
      ⟨Nat.zero_le _, (Finset.mem_Icc.mp (Finset.mem_filter.mp hi₂).1).2.trans hbr⟩ heq)
    fun w hw ↦ by
      obtain ⟨hwP, hwv⟩ := mem_inNeighborFinset.mp hw
      rcases Finset.mem_image.mp hwP with ⟨i, hi, rfl⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hwv⟩, rfl⟩

end Helpers

/-! ### Section 2: Terminal Indegree Helpers and Prefix Set `B` (`main.tex` Claims 5–7) -/

section ClaimsFiveToSeven
variable {V : Type*}

/-- When `x r` dominates `{x 1, ..., x (α - 1)}`, at least `n - #S - 2` (and at least `2`) path
vertices in `{x α, ..., x (r - 2)}` dominate `x r`. -/
theorem card_inNeighborFinset_xr_caseI [Fintype V] [DecidableEq V] {T : Digraph V}
    (hreg : T.IsRegularTournament) {S : Finset V} {x : ℕ → V} {r n : ℕ}
    (hcard : Fintype.card V = 2 * n + 1) (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅))
    (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S) (hxS : ∀ i ≤ r, x i ∉ S)
    (hinj : Set.InjOn x (Set.Icc 0 r)) (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    (hCaseI : ∀ i, 1 ≤ i → i ≤ sectionFourAlpha T S x r - 1 → T.Adj (x r) (x i)) :
    n - #S - 2 ≤
      #(inNeighborFinset T (x r) ((Finset.Icc (sectionFourAlpha T S x r) (r - 2)).image x)) ∧
      2 ≤ #(inNeighborFinset T (x r)
        ((Finset.Icc (sectionFourAlpha T S x r) (r - 2)).image x)) := by
  have hT := hreg.isTournament
  obtain ⟨_, hnS4, _⟩ := hnS_bounds hnS
  obtain ⟨⟨h2α, hαr⟩, _⟩ := sectionFourAlpha_spec hreg hcard hnS hr hxS hinj hadj hnoQ
  have hsub : inNeighborFinset T (x r) ((Finset.Icc 0 r).image x) ⊆
      {x 0, x (r - 1)} ∪
        inNeighborFinset T (x r) ((Finset.Icc (sectionFourAlpha T S x r) (r - 2)).image x) :=
    fun w hw ↦ by
      obtain ⟨hwP, hwr⟩ := mem_inNeighborFinset.mp hw
      rcases Finset.mem_image.mp hwP with ⟨j, hj, rfl⟩
      have hj_le : j ≤ r := (Finset.mem_Icc.mp hj).2
      have hj_ner : j ≠ r := fun h ↦ hT.isLoopless.not_adj_self _ (h ▸ hwr)
      have hj_not_pref : ¬ (1 ≤ j ∧ j ≤ sectionFourAlpha T S x r - 1) := fun ⟨h1, h2⟩ ↦
        hT.isOriented.not_adj_symm hwr (hCaseI j h1 h2)
      by_cases h0r1 : j = 0 ∨ j = r - 1
      · rcases h0r1 with rfl | rfl <;> simp
      · exact Finset.mem_union.mpr (.inr (mem_inNeighborFinset.mpr
          ⟨Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩, hwr⟩))
  have hc := (claim_1_degree_path hreg hcard hnS hr hxS hinj hadj hnoQ).2.trans
    ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  have hpair : #({x 0, x (r - 1)} : Finset V) ≤ 2 := Finset.card_insert_le _ _
  omega

/-- Index-filter formulation of `card_inNeighborFinset_xr_caseI` avoiding `[DecidableEq V]`: at
least `n - #S - 2 ≥ 2` indices `j ∈ [α, r - 2]` satisfy `T.Adj (x j) (x r)`. -/
theorem card_filter_in_xr_caseI [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    (hCaseI : ∀ i, 1 ≤ i → i ≤ sectionFourAlpha T S x r - 1 → T.Adj (x r) (x i))
    [DecidablePred fun j ↦ T.Adj (x j) (x r)] :
    n - #S - 2 ≤
      #((Finset.Icc (sectionFourAlpha T S x r) (r - 2)).filter fun j ↦ T.Adj (x j) (x r)) ∧
      2 ≤ #((Finset.Icc (sectionFourAlpha T S x r) (r - 2)).filter fun j ↦ T.Adj (x j) (x r)) := by
  have heq := @card_inNeighborFinset_image_Icc V (Classical.decEq V) T x r
    (sectionFourAlpha T S x r) (r - 2) hinj (Nat.sub_le r 2) (x r) _
  have hbd := @card_inNeighborFinset_xr_caseI V _ (Classical.decEq V) T hreg S x r n hcard hnS hr
    hxS hinj hadj hnoQ hCaseI
  rwa [heq] at hbd

/-- When `x r` dominates `{x 1, ..., x (α - 1)}`, some prefix index `i ∈ [1, α - 1]` satisfies
`x i ∉ sectionFourB T S x r`. -/
theorem claim_5 [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    (hCaseI : ∀ i, 1 ≤ i → i ≤ sectionFourAlpha T S x r - 1 → T.Adj (x r) (x i)) :
    ∃ i, 1 ≤ i ∧ i ≤ sectionFourAlpha T S x r - 1 ∧ x i ∉ sectionFourB T S x r := by
  classical
  by_contra hnot_ex
  push Not at hnot_ex
  have hT := hreg.isTournament
  obtain ⟨h2S, _, hnS_eq⟩ := hnS_bounds hnS
  have hcA := card_pathComplement hcard hxS hinj
  have hf1 := fact_1 hreg hcard hnS hr hxS hinj hadj hnoQ
  have hf2 := fact_2 hreg hcard hnS hr hxS hinj hadj hnoQ
  have hprop1 := proposition_1 hreg hcard hnS hr hxS hinj hadj hnoQ
  obtain ⟨⟨h2α, hαr⟩, hpref, _, z, hzA, hz_suff, hz_pref⟩ :=
    sectionFourAlpha_spec hreg hcard hnS hr hxS hinj hadj hnoQ
  have hA_pos : 1 ≤ #(pathComplement S x r) := Finset.card_pos.mpr ⟨z, hzA⟩
  let Jr := (Finset.Icc (sectionFourAlpha T S x r) (r - 2)).filter fun l ↦ T.Adj (x l) (x r)
  let I1 := (Finset.Icc (sectionFourAlpha T S x r + 1) (r - 1)).filter fun m ↦ T.Adj (x m) (x 1)
  have hJr_bd : n - #S - 2 ≤ #Jr :=
    (card_filter_in_xr_caseI hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI).1
  have hJr_sub : Jr.image (· + 1) ⊆ I1 := fun m hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨l, hl, rfl⟩
    obtain ⟨hlIcc, hlr⟩ := Finset.mem_filter.mp hl
    obtain ⟨hl1, hl2⟩ := Finset.mem_Icc.mp hlIcc
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      (hprop1.2 l hl1 (by omega) hlr 1 (by omega)).2⟩
  have hJr_shift_card : #(Jr.image (· + 1)) = #Jr :=
    Finset.card_image_of_injOn fun _ _ _ _ h ↦ Nat.succ.inj h
  have hJr_le_I1 : #Jr ≤ #I1 := hJr_shift_card ▸ Finset.card_le_card hJr_sub
  let U_dom : Finset V :=
    insert (x 0) (insert (x r) ((Finset.Icc 3 (sectionFourAlpha T S x r)).image x))
  have hxr_not_Icc3 : x r ∉ (Finset.Icc 3 (sectionFourAlpha T S x r)).image x := fun hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨k, hk, heq⟩
    have hk2 := (Finset.mem_Icc.mp hk).2
    have := hinj ⟨Nat.zero_le k, by omega⟩ ⟨Nat.zero_le r, le_rfl⟩ heq
    omega
  have hx0_not_rest :
      x 0 ∉ insert (x r) ((Finset.Icc 3 (sectionFourAlpha T S x r)).image x) := by
    rw [Finset.mem_insert]; rintro (heq | hm)
    · have := hinj ⟨le_rfl, Nat.zero_le r⟩ ⟨Nat.zero_le r, le_rfl⟩ heq; omega
    · rcases Finset.mem_image.mp hm with ⟨k, hk, heq⟩
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      have := hinj ⟨le_rfl, Nat.zero_le r⟩ ⟨Nat.zero_le k, by omega⟩ heq.symm
      omega
  have hU_card : #U_dom = sectionFourAlpha T S x r := by
    change #(insert (x 0) (insert (x r) ((Finset.Icc 3 (sectionFourAlpha T S x r)).image x))) = _
    rw [Finset.card_insert_of_notMem hx0_not_rest, Finset.card_insert_of_notMem hxr_not_Icc3,
      card_image_Icc_of_injOn 3 (sectionFourAlpha T S x r) hinj (by omega)]
    omega
  have hd_AU : Disjoint (pathComplement S x r) U_dom :=
    Finset.disjoint_right.mpr fun w hw hwA ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact (mem_pathComplement.mp hwA).2 0 (Nat.zero_le r) rfl
      · rcases Finset.mem_insert.mp hw' with rfl | hm
        · exact (mem_pathComplement.mp hwA).2 r le_rfl rfl
        · rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
          have hk2 := (Finset.mem_Icc.mp hk).2
          exact (mem_pathComplement.mp hwA).2 k (by omega) rfl
  have hd_U_hi : Disjoint U_dom
      ((Finset.Icc (sectionFourAlpha T S x r + 1) (r - 1)).image x) :=
    Finset.disjoint_left.mpr fun w hw hhi ↦ by
      rcases Finset.mem_image.mp hhi with ⟨m, hm, rfl⟩
      obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
      rcases Finset.mem_insert.mp hw with heq | hw'
      · have := hinj ⟨Nat.zero_le m, by omega⟩ ⟨le_rfl, Nat.zero_le r⟩ heq; omega
      · rcases Finset.mem_insert.mp hw' with heq | hk_mem
        · have := hinj ⟨Nat.zero_le m, by omega⟩ ⟨Nat.zero_le r, le_rfl⟩ heq; omega
        · rcases Finset.mem_image.mp hk_mem with ⟨k, hk, heq⟩
          have hk2 := (Finset.mem_Icc.mp hk).2
          have := hinj ⟨Nat.zero_le k, by omega⟩ ⟨Nat.zero_le m, by omega⟩ heq
          omega
  have hdom_x1 : ∀ v ∈ pathComplement S x r ∪ U_dom, T.Adj v (x 1) := fun v hv ↦ by
    rcases Finset.mem_union.mp hv with hvA | hvU
    · exact hpref 1 (by omega) v hvA
    · rcases Finset.mem_insert.mp hvU with rfl | hv'
      · exact hadj 0 (by omega)
      · rcases Finset.mem_insert.mp hv' with rfl | hm
        · exact hCaseI 1 le_rfl (by omega)
        · rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
          obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
          have hkB := hnot_ex (k - 1) (by omega) (by omega)
          simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using
            (hprop1.1 (k - 1) (by omega) (by omega) hkB 1 (by omega)).2
  have hin_x1 := add_inNeighbor_le_of_dominates hreg hcard (x 1)
    (pathComplement S x r ∪ U_dom)
    ((Finset.Icc (sectionFourAlpha T S x r + 1) (r - 1)).image x)
    (Finset.disjoint_union_left.mpr ⟨disjoint_pathComplement_image_Icc S x r _ _ (by omega),
      hd_U_hi⟩) hdom_x1
  rw [Finset.card_union_of_disjoint hd_AU, hU_card,
    card_inNeighborFinset_image_Icc hinj (by omega) (x 1)] at hin_x1
  change (#(pathComplement S x r) + sectionFourAlpha T S x r) + #I1 ≤ n at hin_x1
  have h2S_tight : 2 * #S + 2 = n := by omega
  obtain ⟨hn6, hS2⟩ := hnS_eq h2S_tight
  have hAα_eq : #(pathComplement S x r) + sectionFourAlpha T S x r = n - #S := by omega
  have hr_eq : r = n + sectionFourAlpha T S x r := by omega
  have hJr_eq : #Jr = n - #S - 2 := by omega
  have hI1_eq : Jr.image (· + 1) = I1 :=
    Finset.eq_of_subset_of_card_le hJr_sub (by omega)
  have hx1_next : ∀ l, sectionFourAlpha T S x r ≤ l → l ≤ r - 2 → ¬ T.Adj (x l) (x r) →
      T.Adj (x 1) (x (l + 1)) := fun l hl1 hl2 hnlr ↦ by
    refine adj_path_of_not_adj hT hinj (by omega) (by omega) (by omega) fun hl1_1 ↦ hnlr ?_
    have hmI1 : l + 1 ∈ I1 := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hl1_1⟩
    rw [← hI1_eq] at hmI1
    rcases Finset.mem_image.mp hmI1 with ⟨l', hl', heq⟩
    obtain rfl : l' = l := Nat.succ.inj heq
    exact (Finset.mem_filter.mp hl').2
  have hxα_sdiff : outNeighborFinset T (x (sectionFourAlpha T S x r)) (Finset.univ \ S) ⊆
      ((Finset.Icc 0 (sectionFourAlpha T S x r - 2)).image x ∪
        {x (sectionFourAlpha T S x r + 1)}) ∪
        outNeighborFinset T (x (sectionFourAlpha T S x r))
          ((Finset.Icc (sectionFourAlpha T S x r + 2) r).image x) := fun w hw ↦ by
    obtain ⟨hwS, hαw⟩ := mem_outNeighborFinset.mp hw
    rcases mem_pathComplement_or_exists_eq x r hwS with hwA | ⟨j, hj, rfl⟩
    · exact False.elim (hT.isOriented.not_adj_symm hαw (hpref _ le_rfl w hwA))
    · have hj_neα : j ≠ sectionFourAlpha T S x r := fun h ↦
        hT.isLoopless.not_adj_self _ (h ▸ hαw)
      have hj_neα1 : j ≠ sectionFourAlpha T S x r - 1 := fun h ↦ by
        have hadj_prev := hadj (sectionFourAlpha T S x r - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at hadj_prev
        exact hT.isOriented.not_adj_symm hαw (h ▸ hadj_prev)
      by_cases hj_lo : j ≤ sectionFourAlpha T S x r - 2
      · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl
          (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj_lo⟩, rfl⟩))))
      · by_cases hj_mid : j = sectionFourAlpha T S x r + 1
        · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr (by simp [hj_mid]))))
        · exact Finset.mem_union.mpr (.inr (mem_outNeighborFinset.mpr
            ⟨Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, hj⟩, rfl⟩, hαw⟩))
  have hxα_hi_pos : 1 ≤ #(outNeighborFinset T (x (sectionFourAlpha T S x r))
      ((Finset.Icc (sectionFourAlpha T S x r + 2) r).image x)) := by
    have hc1 :=
      (sub_card_le_outNeighborFinset_sdiff hreg hcard (x (sectionFourAlpha T S x r))).trans
        ((Finset.card_le_card hxα_sdiff).trans (Finset.card_union_le _ _))
    have hc2 := Finset.card_union_le
      ((Finset.Icc 0 (sectionFourAlpha T S x r - 2)).image x)
      ({x (sectionFourAlpha T S x r + 1)} : Finset V)
    have hc3 := card_image_Icc_of_injOn 0 (sectionFourAlpha T S x r - 2) hinj (by omega)
    have hc4 : #({x (sectionFourAlpha T S x r + 1)} : Finset V) = 1 := Finset.card_singleton _
    omega
  obtain ⟨w, hw_hi⟩ := Finset.card_pos.mp hxα_hi_pos
  obtain ⟨hw_img, hαw⟩ := mem_outNeighborFinset.mp hw_hi
  rcases Finset.mem_image.mp hw_img with ⟨j, hjIcc, rfl⟩
  obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hjIcc
  have hxα_xr : T.Adj (x (sectionFourAlpha T S x r)) (x r) := by
    by_contra hnαr
    have hj_ner : j ≠ r := fun h ↦ hnαr (h ▸ hαw)
    have hx1_α1 : T.Adj (x 1) (x (sectionFourAlpha T S x r + 1)) :=
      hx1_next (sectionFourAlpha T S x r) le_rfl (by omega) hnαr
    exact not_exists_subset_path_of_no_extend hxS hnoQ hzA (exists_path_blocks_5
      (mem_pathComplement.mp hzA).2 hinj hadj
      (c₀ := 1) (a₂ := 2) (c₂ := sectionFourAlpha T S x r)
      (a₁ := sectionFourAlpha T S x r + 1) (c₁ := j - 1) (a₃ := j)
      (by omega) hx1_α1 (hz_suff (j - 1) (by omega) (by omega)) (hz_pref 2 h2α) hαw)
  have hex_drop : ∃ i, sectionFourAlpha T S x r ≤ i ∧ i ≤ r - 4 ∧
      T.Adj (x i) (x r) ∧ ¬ T.Adj (x (i + 1)) (x r) := by
    by_contra hno_drop
    push Not at hno_drop
    have hall : ∀ d ≤ r - 3 - sectionFourAlpha T S x r,
        T.Adj (x (sectionFourAlpha T S x r + d)) (x r) := fun d hd ↦ by
      induction d with
      | zero => simpa using hxα_xr
      | succ d ih =>
        simpa [Nat.add_assoc] using hno_drop (sectionFourAlpha T S x r + d)
          (Nat.le_add_right _ _) (by omega) (ih (by omega))
    have hsub_Jr : Finset.Icc (sectionFourAlpha T S x r) (r - 3) ⊆ Jr := fun k hk ↦ by
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, by omega⟩, ?_⟩
      simpa [Nat.add_sub_of_le hk1] using hall (k - sectionFourAlpha T S x r) (by omega)
    have hc_Jr := Finset.card_le_card hsub_Jr
    rw [Nat.card_Icc] at hc_Jr
    omega
  obtain ⟨i, hi1, hi2, hxir, hni1r⟩ := hex_drop
  have hx1_i2 : T.Adj (x 1) (x (i + 2)) := hx1_next (i + 1) (by omega) (by omega) hni1r
  have hne_i1_r1 : x (i + 1) ≠ x (r - 1) := fun heq ↦ by
    have := hinj ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ heq; omega
  rcases hT.adj_or_adj hne_i1_r1 with hi1_r1 | hr1_i1
  · exact not_exists_subset_path_of_no_extend hxS hnoQ hzA (exists_path_blocks_5
      (mem_pathComplement.mp hzA).2 hinj hadj
      (c₀ := 1) (a₂ := 2) (c₂ := i + 1) (a₁ := i + 2) (c₁ := r - 2) (a₃ := r - 1)
      (by omega) hx1_i2 (hz_suff (r - 2) (by omega) (by omega)) (hz_pref 2 h2α) hi1_r1)
  · exact not_exists_subset_path_of_no_extend hxS hnoQ hzA (exists_path_blocks_6_z3
      (mem_pathComplement.mp hzA).2 hinj hadj
      (c₀ := 1) (a₃ := 2) (c₃ := i) (a₂ := i + 1) (c₂ := i + 1)
      (a₁ := i + 2) (c₁ := r - 1) (a₄ := r)
      (by omega) hx1_i2 hr1_i1 (hz_suff (i + 1) (by omega) (by omega)) (hz_pref 2 h2α) hxir)

/-- Finset inequality form of `claim_5`: `sectionFourB T S x r` is a proper subset of
`(Finset.Icc 1 (α - 1)).image x`. -/
theorem claim_5_finset [Fintype V] [DecidableEq V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    (hCaseI : ∀ i, 1 ≤ i → i ≤ sectionFourAlpha T S x r - 1 → T.Adj (x r) (x i)) :
    sectionFourB T S x r ≠ (Finset.Icc 1 (sectionFourAlpha T S x r - 1)).image x := fun heq ↦ by
  obtain ⟨i, hi1, hi2, hnot⟩ := claim_5 hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI
  exact hnot (heq ▸ Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi1, hi2⟩, rfl⟩)

/-- When `x r` dominates `{x 1, ..., x (α - 1)}`, `sectionFourB T S x r` is nonempty. -/
theorem claim_6 [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    (hCaseI : ∀ i, 1 ≤ i → i ≤ sectionFourAlpha T S x r - 1 → T.Adj (x r) (x i)) :
    (sectionFourB T S x r).Nonempty := by
  classical
  by_contra hnot_ne
  have hB_emp : sectionFourB T S x r = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot_ne
  have hT := hreg.isTournament; obtain ⟨h2S, _, _⟩ := hnS_bounds hnS
  have hcA := card_pathComplement hcard hxS hinj
  have hf2 := fact_2 hreg hcard hnS hr hxS hinj hadj hnoQ
  have hprop1 := proposition_1 hreg hcard hnS hr hxS hinj hadj hnoQ
  obtain ⟨⟨h2α, hαr⟩, hpref, _, z, hzA, hz_suff, _⟩ :=
    sectionFourAlpha_spec hreg hcard hnS hr hxS hinj hadj hnoQ
  have hA_pos : 1 ≤ #(pathComplement S x r) := Finset.card_pos.mpr ⟨z, hzA⟩
  let T1_set : Finset V := (Finset.Icc 1 (sectionFourAlpha T S x r - 1)).image x
  let S_hi : Finset V := (Finset.Icc (sectionFourAlpha T S x r + 2) r).image x
  have hT1_card : #T1_set = sectionFourAlpha T S x r - 1 :=
    (card_image_Icc_of_injOn 1 (sectionFourAlpha T S x r - 1) hinj (by omega)).trans (by omega)
  have hShi_card : #S_hi = r - sectionFourAlpha T S x r - 1 :=
    (card_image_Icc_of_injOn (sectionFourAlpha T S x r + 2) r hinj le_rfl).trans (by omega)
  have hd_AS : Disjoint (pathComplement S x r) S_hi :=
    disjoint_pathComplement_image_Icc S x r _ r le_rfl
  have hd_AT1 : Disjoint (pathComplement S x r) T1_set :=
    disjoint_pathComplement_image_Icc S x r 1 _ (by omega)
  have hd_T1S : Disjoint T1_set S_hi := disjoint_image_Icc_of_lt hinj (by omega) le_rfl
  have hdom_T1 : ∀ w ∈ pathComplement S x r ∪ S_hi, ∀ u ∈ T1_set, T.Adj w u := fun w hw u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩; obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    rcases Finset.mem_union.mp hw with hwA | hwS
    · exact hpref i (by omega) w hwA
    · rcases Finset.mem_image.mp hwS with ⟨b, hb, rfl⟩; obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
      refine adj_path_of_not_adj hT hinj hb2 (by omega) (by omega) fun hib ↦ ?_
      exact Finset.notMem_empty _ (hB_emp ▸
        (x_mem_sectionFourB_iff hinj (by omega)).mpr ⟨⟨hi1, hi2⟩, b, hb1, hb2, hib⟩)
  by_cases hT1_reg : (T.induce (T1_set : Set V)).IsRegularTournament
  · have hx1_T1 : x 1 ∈ T1_set :=
      Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
    obtain ⟨_, hdeg_reg⟩ := regular_induce_finset_degree ⟨x 1, hx1_T1⟩ hT1_reg
    have hx1_deg := (hdeg_reg (x 1) hx1_T1).1
    have hx0_not_AS : x 0 ∉ pathComplement S x r ∪ S_hi := by
      rw [Finset.mem_union]; rintro (hA | hS)
      · exact (mem_pathComplement.mp hA).2 0 (Nat.zero_le r) rfl
      · rcases Finset.mem_image.mp hS with ⟨b, hb, heq⟩; obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
        have := hinj ⟨Nat.zero_le b, hb2⟩ ⟨le_rfl, Nat.zero_le r⟩ heq; omega
    have hx0_not_T1 : x 0 ∉ T1_set := fun h ↦ by
      rcases Finset.mem_image.mp h with ⟨i, hi, heq⟩; obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      have := hinj ⟨Nat.zero_le i, by omega⟩ ⟨le_rfl, Nat.zero_le r⟩ heq; omega
    have hin1 := add_inNeighbor_le_of_dominates hreg hcard (x 1)
      (insert (x 0) (pathComplement S x r ∪ S_hi)) T1_set
      (Finset.disjoint_insert_left.mpr ⟨hx0_not_T1,
        Finset.disjoint_union_left.mpr ⟨hd_AT1, hd_T1S.symm⟩⟩)
      fun w hw ↦ (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hadj 0 (by omega))
        (fun h ↦ hdom_T1 w h (x 1) hx1_T1)
    rw [Finset.card_insert_of_notMem hx0_not_AS, Finset.card_union_of_disjoint hd_AS,
      hShi_card] at hin1
    rw [hT1_card] at hx1_deg; omega
  · obtain ⟨u, huT1, hu_strict⟩ := exists_two_mul_inDegreeIn_strict_of_not_regular hT hT1_reg
    have hinu := add_inNeighbor_le_of_dominates hreg hcard u (pathComplement S x r ∪ S_hi) T1_set
      (Finset.disjoint_union_left.mpr ⟨hd_AT1, hd_T1S.symm⟩) fun w hw ↦ hdom_T1 w hw u huT1
    rw [Finset.card_union_of_disjoint hd_AS, hShi_card] at hinu; rw [hT1_card] at hu_strict
    have hα_eq : sectionFourAlpha T S x r = n - 1 := by omega
    have hJr2 := (card_filter_in_xr_caseI hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI).2
    obtain ⟨i, hiJr⟩ := Finset.card_pos.mp (by omega : 0 < #((Finset.Icc
      (sectionFourAlpha T S x r) (r - 2)).filter fun j ↦ T.Adj (x j) (x r)))
    obtain ⟨hiIcc, hxir⟩ := Finset.mem_filter.mp hiJr; obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hiIcc
    let P_pref : Finset V := (Finset.Icc 0 (sectionFourAlpha T S x r - 1)).image x
    have hP_card : #P_pref = sectionFourAlpha T S x r :=
      (card_image_Icc_of_injOn 0 (sectionFourAlpha T S x r - 1) hinj (by omega)).trans (by omega)
    have hxi2_not_P : x (i + 2) ∉ P_pref := fun h ↦ by
      rcases Finset.mem_image.mp h with ⟨m, hm, heq⟩; have hm2 := (Finset.mem_Icc.mp hm).2
      have := hinj ⟨Nat.zero_le m, by omega⟩ ⟨Nat.zero_le _, by omega⟩ heq; omega
    have hz_not_rest : z ∉ insert (x (i + 2)) P_pref := by
      rw [Finset.mem_insert]; rintro (heq | hm)
      · exact (mem_pathComplement.mp hzA).2 (i + 2) (by omega) heq
      · rcases Finset.mem_image.mp hm with ⟨m, hmIcc, rfl⟩; have hm2 := (Finset.mem_Icc.mp hmIcc).2
        exact (mem_pathComplement.mp hzA).2 m (by omega) rfl
    have hout_i1 := add_outNeighbor_le_of_dominates hreg hcard (x (i + 1))
      (insert z (insert (x (i + 2)) P_pref)) ∅ (Finset.disjoint_empty_right _) fun w hw ↦ by
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hz_suff (i + 1) (by omega) (by omega)
        · rcases Finset.mem_insert.mp hw' with rfl | hm
          · exact hadj (i + 1) (by omega)
          · rcases Finset.mem_image.mp hm with ⟨m, hmIcc, rfl⟩
            have hm2 := (Finset.mem_Icc.mp hmIcc).2
            exact (hprop1.2 i hi1 (by omega) hxir m (by omega)).2
    rw [Finset.card_insert_of_notMem hz_not_rest, Finset.card_insert_of_notMem hxi2_not_P,
      hP_card] at hout_i1; omega

/-- When `x r` dominates `{x 1, ..., x (α - 1)}`, the canonical split index satisfies `3 ≤ α`,
hence `pathComplement S x r` dominates `x 3`. -/
theorem three_le_alpha_of_caseI [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    (hCaseI : ∀ i, 1 ≤ i → i ≤ sectionFourAlpha T S x r - 1 → T.Adj (x r) (x i)) :
    3 ≤ sectionFourAlpha T S x r ∧ ∀ a ∈ pathComplement S x r, T.Adj a (x 3) := by
  obtain ⟨⟨h2α, _⟩, hpref, _⟩ := sectionFourAlpha_spec hreg hcard hnS hr hxS hinj hadj hnoQ
  have h3α : 3 ≤ sectionFourAlpha T S x r := by
    by_contra hlt3; have hα2 : sectionFourAlpha T S x r = 2 := by omega
    obtain ⟨i, hi1, hi2, hnotB⟩ := claim_5 hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI
    obtain ⟨v, hvB⟩ := claim_6 hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI
    obtain ⟨j, ⟨hj1, hj2⟩, _, rfl⟩ := mem_sectionFourB_iff.mp hvB
    obtain rfl : i = 1 := by omega
    obtain rfl : j = 1 := by omega
    exact hnotB hvB
  exact ⟨h3α, fun a ha ↦ hpref 3 h3α a ha⟩

/-- Lower bound `2 * n - 2 * #S - α - 3 ≤ #(sectionFourB T S x r)` when `x r` dominates
`{x 1, ..., x (α - 1)}`. -/
theorem claim_7 [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    (hCaseI : ∀ i, 1 ≤ i → i ≤ sectionFourAlpha T S x r - 1 → T.Adj (x r) (x i)) :
    2 * n - 2 * #S - sectionFourAlpha T S x r - 3 ≤ #(sectionFourB T S x r) := by
  classical
  have hT := hreg.isTournament
  have hcA := card_pathComplement hcard hxS hinj
  obtain ⟨⟨h2α, hαr⟩, hpref, _⟩ := sectionFourAlpha_spec hreg hcard hnS hr hxS hinj hadj hnoQ
  let T1_set : Finset V := (Finset.Icc 1 (sectionFourAlpha T S x r - 1)).image x
  let T2 : Finset V := T1_set \ sectionFourB T S x r
  let S_hi : Finset V := (Finset.Icc (sectionFourAlpha T S x r + 2) r).image x
  have hT1_card : #T1_set = sectionFourAlpha T S x r - 1 :=
    (card_image_Icc_of_injOn 1 (sectionFourAlpha T S x r - 1) hinj (by omega)).trans (by omega)
  have hShi_card : #S_hi = r - sectionFourAlpha T S x r - 1 :=
    (card_image_Icc_of_injOn (sectionFourAlpha T S x r + 2) r hinj le_rfl).trans (by omega)
  have hT2_add : #T2 + #(sectionFourB T S x r) = sectionFourAlpha T S x r - 1 := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset (sectionFourB_subset_image_Icc T S x r), hT1_card]
  let I_T2 := (Finset.Icc 1 (sectionFourAlpha T S x r - 1)).filter fun i ↦
    x i ∉ sectionFourB T S x r
  obtain ⟨i₀, hi₀1, hi₀2, hni₀B⟩ := claim_5 hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI
  have hI_ne : I_T2.Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi₀1, hi₀2⟩, hni₀B⟩⟩
  have hd_AS : Disjoint (pathComplement S x r) S_hi :=
    disjoint_pathComplement_image_Icc S x r _ r le_rfl
  have hd_AT2 : Disjoint (pathComplement S x r) T2 :=
    (disjoint_pathComplement_image_Icc S x r 1 _ (by omega)).mono_right Finset.sdiff_subset
  have hd_T2S : Disjoint T2 S_hi :=
    (disjoint_image_Icc_of_lt hinj (by omega) le_rfl).mono_left Finset.sdiff_subset
  have hdom_T2 : ∀ w ∈ pathComplement S x r ∪ S_hi, ∀ u ∈ T2, T.Adj w u := fun w hw u hu ↦ by
    obtain ⟨huT1, hnuB⟩ := Finset.mem_sdiff.mp hu
    rcases Finset.mem_image.mp huT1 with ⟨i, hi, rfl⟩
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    rcases Finset.mem_union.mp hw with hwA | hwS
    · exact hpref i (by omega) w hwA
    · rcases Finset.mem_image.mp hwS with ⟨b, hb, rfl⟩
      obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
      exact adj_path_of_not_adj hT hinj hb2 (by omega) (by omega) fun hib ↦
        hnuB ((x_mem_sectionFourB_iff hinj (by omega)).mpr ⟨⟨hi1, hi2⟩, b, hb1, hb2, hib⟩)
  by_cases hT2_reg : (T.induce (T2 : Set V)).IsRegularTournament
  · let q := I_T2.min' hI_ne
    obtain ⟨hqIcc, hnqB⟩ := Finset.mem_filter.mp (Finset.min'_mem I_T2 hI_ne)
    obtain ⟨hq1, hq2⟩ := Finset.mem_Icc.mp hqIcc
    have hxq_T2 : x q ∈ T2 := Finset.mem_sdiff.mpr
      ⟨Finset.mem_image.mpr ⟨q, hqIcc, rfl⟩, hnqB⟩
    have hT2_pos : 1 ≤ #T2 := Finset.card_pos.mpr ⟨x q, hxq_T2⟩
    obtain ⟨_, hdeg_reg⟩ := regular_induce_finset_degree ⟨x q, hxq_T2⟩ hT2_reg
    have hxq_deg := (hdeg_reg (x q) hxq_T2).1
    have hxq1_not_AS : x (q - 1) ∉ pathComplement S x r ∪ S_hi := by
      rw [Finset.mem_union]; rintro (hA | hS)
      · exact (mem_pathComplement.mp hA).2 (q - 1) (by omega) rfl
      · rcases Finset.mem_image.mp hS with ⟨b, hb, heq⟩
        obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
        have := hinj ⟨Nat.zero_le b, hb2⟩ ⟨Nat.zero_le _, by omega⟩ heq
        omega
    have hxq1_not_T2 : x (q - 1) ∉ T2 := fun hmem ↦ by
      obtain ⟨hT1, hnB⟩ := Finset.mem_sdiff.mp hmem
      rcases Finset.mem_image.mp hT1 with ⟨j, hjIcc, heq⟩
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hjIcc
      have hjeq := hinj ⟨Nat.zero_le j, by omega⟩ ⟨Nat.zero_le _, by omega⟩ heq
      have hq1_mem : q - 1 ∈ I_T2 := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hnB⟩
      have := Finset.min'_le I_T2 (q - 1) hq1_mem
      omega
    have hadj_q1 : T.Adj (x (q - 1)) (x q) := by
      have hq_eq : q - 1 + 1 = q := Nat.sub_add_cancel hq1
      exact hq_eq ▸ hadj (q - 1) (by omega)
    have hinq := add_inNeighbor_le_of_dominates hreg hcard (x q)
      (insert (x (q - 1)) (pathComplement S x r ∪ S_hi)) T2
      (Finset.disjoint_insert_left.mpr ⟨hxq1_not_T2,
        Finset.disjoint_union_left.mpr ⟨hd_AT2, hd_T2S.symm⟩⟩)
      fun w hw ↦ (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hadj_q1)
        (fun h ↦ hdom_T2 w h (x q) hxq_T2)
    rw [Finset.card_insert_of_notMem hxq1_not_AS, Finset.card_union_of_disjoint hd_AS,
      hShi_card] at hinq
    omega
  · obtain ⟨u, huT2, hu_strict⟩ := exists_two_mul_inDegreeIn_strict_of_not_regular hT hT2_reg
    have hinu := add_inNeighbor_le_of_dominates hreg hcard u (pathComplement S x r ∪ S_hi) T2
      (Finset.disjoint_union_left.mpr ⟨hd_AT2, hd_T2S.symm⟩) fun w hw ↦ hdom_T2 w hw u huT2
    rw [Finset.card_union_of_disjoint hd_AS, hShi_card] at hinu
    omega

end ClaimsFiveToSeven

/-! ### Section 3: Suffix Bridge Set `M`, Proposition 2, and Claims 8–9 (`main.tex` L623–660) -/

section SetMAndClaimsEightNine
variable {V : Type*}

/-- Suffix bridge subset `M = {x j | α + 2 ≤ j ≤ r - 1 ∧ ∃ i < α, x i → x j}` of vertices inside
`{x (α + 2), ..., x (r - 1)}` dominated by at least one vertex in `{x 0, ..., x (α - 1)}`. -/
noncomputable def sectionFourM [Fintype V] (T : Digraph V) (S : Finset V) (x : ℕ → V)
    (r : ℕ) : Finset V :=
  @Finset.image ℕ V (Classical.decEq V) x
    (@Finset.filter ℕ (fun j ↦ ∃ i < sectionFourAlpha T S x r, T.Adj (x i) (x j))
      (Classical.decPred _) (Finset.Icc (sectionFourAlpha T S x r + 2) (r - 1)))

/-- Definitional unfolding of `sectionFourM`. -/
lemma sectionFourM_def [Fintype V] (T : Digraph V) (S : Finset V) (x : ℕ → V) (r : ℕ) :
    sectionFourM T S x r =
      @Finset.image ℕ V (Classical.decEq V) x
        (@Finset.filter ℕ (fun j ↦ ∃ i < sectionFourAlpha T S x r, T.Adj (x i) (x j))
          (Classical.decPred _) (Finset.Icc (sectionFourAlpha T S x r + 2) (r - 1))) := by rfl

/-- Membership characterization for `sectionFourM T S x r`. -/
@[simp] theorem mem_sectionFourM_iff [Fintype V] {T : Digraph V} {S : Finset V} {x : ℕ → V}
    {r : ℕ} {v : V} :
    v ∈ sectionFourM T S x r ↔
      ∃ j, (sectionFourAlpha T S x r + 2 ≤ j ∧ j ≤ r - 1) ∧
        (∃ i < sectionFourAlpha T S x r, T.Adj (x i) (x j)) ∧ x j = v := by
  rw [sectionFourM_def]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨by rintro ⟨j, ⟨hj, i, hi, hadj⟩, rfl⟩; exact ⟨j, hj, ⟨i, hi, hadj⟩, rfl⟩,
    by rintro ⟨j, hj, ⟨i, hi, hadj⟩, rfl⟩; exact ⟨j, ⟨hj, i, hi, hadj⟩, rfl⟩⟩

/-- Index-level membership characterization for `x j ∈ sectionFourM T S x r` when `x` is
injective on `[0, r]` and `j ≤ r`. -/
theorem x_mem_sectionFourM_iff [Fintype V] {T : Digraph V} {S : Finset V} {x : ℕ → V}
    {r j : ℕ} (hinj : Set.InjOn x (Set.Icc 0 r)) (hj : j ≤ r) :
    x j ∈ sectionFourM T S x r ↔
      (sectionFourAlpha T S x r + 2 ≤ j ∧ j ≤ r - 1) ∧
        ∃ i < sectionFourAlpha T S x r, T.Adj (x i) (x j) := by
  rw [mem_sectionFourM_iff]
  refine ⟨fun ⟨j', hj', hi, heq⟩ ↦ ?_, fun ⟨hj_bd, hi⟩ ↦ ⟨j, hj_bd, hi, rfl⟩⟩
  obtain rfl : j' = j := hinj ⟨Nat.zero_le j', hj'.2.trans (Nat.sub_le r 1)⟩ ⟨Nat.zero_le j, hj⟩ heq
  exact ⟨hj', hi⟩

/-- `sectionFourM T S x r` is contained in `(Finset.Icc (α + 2) (r - 1)).image x`. -/
theorem sectionFourM_subset_image_Icc [Fintype V] [DecidableEq V] (T : Digraph V) (S : Finset V)
    (x : ℕ → V) (r : ℕ) :
    sectionFourM T S x r ⊆ (Finset.Icc (sectionFourAlpha T S x r + 2) (r - 1)).image x :=
  fun _ hv ↦ by
    obtain ⟨j, hj, _, rfl⟩ := mem_sectionFourM_iff.mp hv
    exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr hj, rfl⟩

/-- Predecessor arc orientation for vertices in `sectionFourM T S x r`: if `α + 2 ≤ j ≤ r - 1` and
`x j ∈ sectionFourM T S x r`, then `¬ T.Adj (x (j - 1)) (x r)` and `T.Adj (x r) (x (j - 1))`. -/
theorem proposition_2 [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1)) :
    ∀ j, sectionFourAlpha T S x r + 2 ≤ j → j ≤ r - 1 → x j ∈ sectionFourM T S x r →
      ¬ T.Adj (x (j - 1)) (x r) ∧ T.Adj (x r) (x (j - 1)) := by
  have hT := hreg.isTournament
  have hprop1 := proposition_1 hreg hcard hnS hr hxS hinj hadj hnoQ
  intro j hj1 hj2 hxjM
  obtain ⟨_, i, hiα, hxij⟩ := (x_mem_sectionFourM_iff hinj (by omega)).mp hxjM
  have hnot : ¬ T.Adj (x (j - 1)) (x r) := fun hj1_r ↦ by
    have hnot_ij := (hprop1.2 (j - 1) (by omega) (by omega) hj1_r i hiα).1
    rw [Nat.sub_add_cancel (by omega)] at hnot_ij
    exact hnot_ij hxij
  exact ⟨hnot, adj_path_of_not_adj hT hinj le_rfl (by omega) (by omega) hnot⟩

/-- When `x r` dominates `{x 1, ..., x (α - 1)}`, some index `j ∈ [α + 2, r - 1]` satisfies
`x j ∉ sectionFourM T S x r`. -/
theorem claim_8 [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    (hCaseI : ∀ i, 1 ≤ i → i ≤ sectionFourAlpha T S x r - 1 → T.Adj (x r) (x i)) :
    ∃ j, sectionFourAlpha T S x r + 2 ≤ j ∧ j ≤ r - 1 ∧ x j ∉ sectionFourM T S x r := by
  classical
  by_contra hnot_ex
  push Not at hnot_ex
  have hprop2 := proposition_2 hreg hcard hnS hr hxS hinj hadj hnoQ
  have hJr2 := (card_filter_in_xr_caseI hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI).2
  have hsub : ((Finset.Icc (sectionFourAlpha T S x r) (r - 2)).filter fun k ↦
      T.Adj (x k) (x r)) ⊆ {sectionFourAlpha T S x r} := fun k hk ↦ by
    obtain ⟨hkIcc, hkr⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hkIcc
    by_cases hkeq : k = sectionFourAlpha T S x r
    · exact Finset.mem_singleton.mpr hkeq
    · exact False.elim ((hprop2 (k + 1) (by omega) (by omega)
        (hnot_ex (k + 1) (by omega) (by omega))).1 hkr)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hc
  omega

/-- Finset inequality form of `claim_8`: `sectionFourM T S x r` is a proper subset of
`(Finset.Icc (α + 2) (r - 1)).image x`. -/
theorem claim_8_finset [Fintype V] [DecidableEq V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    (hCaseI : ∀ i, 1 ≤ i → i ≤ sectionFourAlpha T S x r - 1 → T.Adj (x r) (x i)) :
    sectionFourM T S x r ≠ (Finset.Icc (sectionFourAlpha T S x r + 2) (r - 1)).image x :=
  fun heq ↦ by
    obtain ⟨j, hj1, hj2, hnot⟩ := claim_8 hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI
    exact hnot (heq ▸ Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hj2⟩, rfl⟩)

/-- Lower bound `2 * n - 2 * #S - α - 3 ≤ 2 * #(sectionFourM T S x r)` when `x r` dominates
`{x 1, ..., x (α - 1)}`. -/
theorem claim_9 [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    (hCaseI : ∀ i, 1 ≤ i → i ≤ sectionFourAlpha T S x r - 1 → T.Adj (x r) (x i)) :
    2 * n - 2 * #S - sectionFourAlpha T S x r - 3 ≤ 2 * #(sectionFourM T S x r) := by
  classical
  have hT := hreg.isTournament; have hcA := card_pathComplement hcard hxS hinj
  obtain ⟨⟨h2α, hαr⟩, hpref, _⟩ := sectionFourAlpha_spec hreg hcard hnS hr hxS hinj hadj hnoQ
  let T1_set : Finset V := (Finset.Icc 1 (sectionFourAlpha T S x r - 1)).image x
  let S_hi : Finset V := (Finset.Icc (sectionFourAlpha T S x r + 2) r).image x
  let U_noM : Finset V := S_hi \ sectionFourM T S x r
  have hT1_card : #T1_set = sectionFourAlpha T S x r - 1 :=
    (card_image_Icc_of_injOn 1 (sectionFourAlpha T S x r - 1) hinj (by omega)).trans (by omega)
  have hShi_card : #S_hi = r - sectionFourAlpha T S x r - 1 :=
    (card_image_Icc_of_injOn (sectionFourAlpha T S x r + 2) r hinj le_rfl).trans (by omega)
  have hM_sub_Shi : sectionFourM T S x r ⊆ S_hi :=
    (sectionFourM_subset_image_Icc T S x r).trans
      (Finset.image_subset_image (Finset.Icc_subset_Icc_right (Nat.sub_le r 1)))
  have hU_add : #U_noM + #(sectionFourM T S x r) = r - sectionFourAlpha T S x r - 1 := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset hM_sub_Shi, hShi_card]
  have hd_AU : Disjoint (pathComplement S x r) U_noM :=
    (disjoint_pathComplement_image_Icc S x r _ r le_rfl).mono_right Finset.sdiff_subset
  have hd_AT1 : Disjoint (pathComplement S x r) T1_set :=
    disjoint_pathComplement_image_Icc S x r 1 _ (by omega)
  have hd_T1U : Disjoint T1_set U_noM :=
    (disjoint_image_Icc_of_lt hinj (by omega) le_rfl).mono_right Finset.sdiff_subset
  have hdom_T1 : ∀ w ∈ pathComplement S x r ∪ U_noM, ∀ u ∈ T1_set, T.Adj w u := fun w hw u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩; obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    rcases Finset.mem_union.mp hw with hwA | hwU
    · exact hpref i (by omega) w hwA
    · obtain ⟨hwS, hnwM⟩ := Finset.mem_sdiff.mp hwU
      rcases Finset.mem_image.mp hwS with ⟨j, hj, rfl⟩; obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      by_cases hjr : j = r
      · exact hjr ▸ hCaseI i hi1 hi2
      · exact adj_path_of_not_adj hT hinj hj2 (by omega) (by omega) fun hij ↦
          hnwM ((x_mem_sectionFourM_iff hinj hj2).mpr ⟨⟨hj1, by omega⟩, i, by omega, hij⟩)
  by_cases hT1_reg : (T.induce (T1_set : Set V)).IsRegularTournament
  · have hx1_T1 : x 1 ∈ T1_set :=
      Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
    obtain ⟨_, hdeg_reg⟩ := regular_induce_finset_degree ⟨x 1, hx1_T1⟩ hT1_reg
    have hx1_deg := (hdeg_reg (x 1) hx1_T1).1
    have hx0_not_AU : x 0 ∉ pathComplement S x r ∪ U_noM := by
      rw [Finset.mem_union]; rintro (hA | hU)
      · exact (mem_pathComplement.mp hA).2 0 (Nat.zero_le r) rfl
      · rcases Finset.mem_image.mp (Finset.sdiff_subset hU) with ⟨j, hj, heq⟩
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
        have := hinj ⟨Nat.zero_le j, hj2⟩ ⟨le_rfl, Nat.zero_le r⟩ heq; omega
    have hx0_not_T1 : x 0 ∉ T1_set := fun h ↦ by
      rcases Finset.mem_image.mp h with ⟨i, hi, heq⟩; obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      have := hinj ⟨Nat.zero_le i, by omega⟩ ⟨le_rfl, Nat.zero_le r⟩ heq; omega
    have hin1 := add_inNeighbor_le_of_dominates hreg hcard (x 1)
      (insert (x 0) (pathComplement S x r ∪ U_noM)) T1_set
      (Finset.disjoint_insert_left.mpr ⟨hx0_not_T1,
        Finset.disjoint_union_left.mpr ⟨hd_AT1, hd_T1U.symm⟩⟩)
      fun w hw ↦ (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hadj 0 (by omega))
        (fun h ↦ hdom_T1 w h (x 1) hx1_T1)
    rw [Finset.card_insert_of_notMem hx0_not_AU, Finset.card_union_of_disjoint hd_AU] at hin1
    rw [hT1_card] at hx1_deg; omega
  · obtain ⟨u, huT1, hu_strict⟩ := exists_two_mul_inDegreeIn_strict_of_not_regular hT hT1_reg
    have hinu := add_inNeighbor_le_of_dominates hreg hcard u (pathComplement S x r ∪ U_noM) T1_set
      (Finset.disjoint_union_left.mpr ⟨hd_AT1, hd_T1U.symm⟩) fun w hw ↦ hdom_T1 w hw u huT1
    rw [Finset.card_union_of_disjoint hd_AU] at hinu; rw [hT1_card] at hu_strict; omega

/-- When `x r` dominates `{x 1, ..., x (α - 1)}`, `sectionFourM T S x r` is nonempty. -/
theorem sectionFourM_nonempty [Fintype V] {T : Digraph V} (hreg : T.IsRegularTournament)
    {S : Finset V} {x : ℕ → V} {r n : ℕ} (hcard : Fintype.card V = 2 * n + 1)
    (hnS : (5 ≤ n ∧ 2 * #S + 2 ≤ n) ∨ (n = 4 ∧ S = ∅)) (hr : 3 ≤ r ∧ r + 1 ≤ 2 * n - #S)
    (hxS : ∀ i ≤ r, x i ∉ S) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hnoQ : ¬ (T.induce (S : Set V)ᶜ).HasDirectedPathOfLength
      ⟨x 0, hxS 0 (Nat.zero_le _)⟩ ⟨x r, hxS r le_rfl⟩ (r + 1))
    (hCaseI : ∀ i, 1 ≤ i → i ≤ sectionFourAlpha T S x r - 1 → T.Adj (x r) (x i)) :
    (sectionFourM T S x r).Nonempty := by
  classical
  by_contra hnot_ne
  have hM_emp : sectionFourM T S x r = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot_ne
  have hT := hreg.isTournament; obtain ⟨h2S, _, _⟩ := hnS_bounds hnS
  have hc9 := claim_9 hreg hcard hnS hr hxS hinj hadj hnoQ hCaseI
  rw [hM_emp, Finset.card_empty, Nat.mul_zero] at hc9
  have hf2 := fact_2 hreg hcard hnS hr hxS hinj hadj hnoQ
  obtain ⟨⟨h2α, hαr⟩, _, _, z, hzA, _⟩ :=
    sectionFourAlpha_spec hreg hcard hnS hr hxS hinj hadj hnoQ
  have hA_pos : 1 ≤ #(pathComplement S x r) := Finset.card_pos.mpr ⟨z, hzA⟩
  have hα_eq : sectionFourAlpha T S x r = n - 1 := by omega
  have hA_eq1 : #(pathComplement S x r) = 1 := by omega
  have hadj_Ar := (claim_4_adj hreg hcard hnS hr hxS hinj hadj hnoQ).2
  let P_pref : Finset V := (Finset.Icc 0 (sectionFourAlpha T S x r - 1)).image x
  have hP_card : #P_pref = sectionFourAlpha T S x r :=
    (card_image_Icc_of_injOn 0 (sectionFourAlpha T S x r - 1) hinj (by omega)).trans (by omega)
  have hd_AP : Disjoint (pathComplement S x r) P_pref :=
    disjoint_pathComplement_image_Icc S x r 0 _ (by omega)
  have hxr_not_AP : x r ∉ pathComplement S x r ∪ P_pref := by
    rw [Finset.mem_union]; rintro (hA | hP)
    · exact (mem_pathComplement.mp hA).2 r le_rfl rfl
    · rcases Finset.mem_image.mp hP with ⟨i, hi, heq⟩; have hi2 := (Finset.mem_Icc.mp hi).2
      have := hinj ⟨Nat.zero_le i, by omega⟩ ⟨Nat.zero_le r, le_rfl⟩ heq; omega
  have hout_r1 := add_outNeighbor_le_of_dominates hreg hcard (x (r - 1))
    (insert (x r) (pathComplement S x r ∪ P_pref)) ∅ (Finset.disjoint_empty_right _) fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · simpa [Nat.sub_add_cancel (by omega : 1 ≤ r)] using hadj (r - 1) (by omega)
      · rcases Finset.mem_union.mp hw' with hwA | hwP
        · exact hadj_Ar w hwA (r - 1) (by omega) (by omega)
        · rcases Finset.mem_image.mp hwP with ⟨i, hi, rfl⟩; have hi2 := (Finset.mem_Icc.mp hi).2
          refine adj_path_of_not_adj hT hinj (by omega) (by omega) (by omega) fun hir1 ↦ ?_
          have hmemM : x (r - 1) ∈ sectionFourM T S x r :=
            (x_mem_sectionFourM_iff hinj (by omega)).mpr ⟨⟨by omega, le_rfl⟩, i, by omega, hir1⟩
          exact Finset.notMem_empty _ (hM_emp ▸ hmemM)
  rw [Finset.card_insert_of_notMem hxr_not_AP, Finset.card_union_of_disjoint hd_AP,
    hP_card] at hout_r1; omega

end SetMAndClaimsEightNine

end Papers.arxiv_2112_08807
