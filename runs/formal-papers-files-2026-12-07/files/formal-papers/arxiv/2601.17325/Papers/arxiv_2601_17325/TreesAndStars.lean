module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, Pragya Verma, "Bounds on Linear
   Turán Number for Trees", arXiv:2601.17325 (arXiv:2601.17325v4),
   https://arxiv.org/abs/2601.17325. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2601_17325.Defs
public import Papers.arxiv_2601_17325.BFourConfig

/-!
# Linear Stars and General Hypertree Lower Bounds (`arXiv:2601.17325v4`)

This module formalizes Sections 2 and 3 of Rajat Adak and Pragya Verma, *Bounds on Linear Turán
Number for Trees* (`arXiv:2601.17325v4`), proved under standard Lean axioms:

1. **Linear Turán bound and `(k - 1)`-regularity characterization for stars**:
   - `mul_card_edges_le_of_not_embeds_starHypergraph`,
     `linearExtremalNumber_starHypergraph_le`, and
     `linearExtremalNumber_starHypergraph_real_le`:
     for `2 ≤ r` and `1 ≤ k`, $ex_r^{\mathrm{lin}}(n, S_k^r) \le n(k - 1) / r$.
   - `linearExtremalNumber_starHypergraph_four_le` and
     `linearExtremalNumber_starHypergraph_four_real_le`:
     for `3 ≤ r`, $ex_r^{\mathrm{lin}}(n, S_4^r) \le 3n / r$.
   - `mul_card_edges_eq_iff_forall_degree_eq_of_isLinear` and
     `card_edges_real_eq_iff_forall_degree_eq_of_isLinear`:
     a linear $S_k^r$-free `r`-uniform hypergraph meets the upper bound if and only if it is
     `(k - 1)`-regular.
   - `linearExtremalNumber_starHypergraph_eq_iff_exists_regular` and
     `linearExtremalNumber_starHypergraph_real_eq_iff_exists_regular`:
     extremal equality holds on `n` vertices if and only if a `(k - 1)`-regular linear `r`-uniform
     hypergraph on `Fin n` exists.
   - `dvd_mul_sub_one_of_forall_degree_eq` and
     `mul_le_card_sub_one_of_isLinear_of_forall_degree_eq`:
     necessary conditions `r ∣ n(k - 1)` and `(k - 1)(r - 1) ≤ n - 1` for the existence of a
     `(k - 1)`-regular linear `r`-uniform hypergraph.
   - `exists_isLinear_forall_degree_eq_ten_four_three` and
     `linearExtremalNumber_starHypergraph_four_three_ten`:
     Desargues $(10_3)$-configuration counterexample refuting the nonexistence claim at
     `(n, k, r) = (10, 4, 3)` ($ex_3^{\mathrm{lin}}(10, S_4^3) = 10$).
   - `not_exists_isLinear_forall_degree_eq_of_mul_lt`,
     `not_exists_isLinear_forall_degree_eq_eight_three_four`, and
     `mul_linearExtremalNumber_starHypergraph_three_four_eight_lt`:
     general blocking-set obstruction `n(k - 1) < r(1 + r(k - 2))` and the sharp non-sufficiency
     repair at `(n, k, r) = (8, 3, 4)` ($4 \cdot ex_4^{\mathrm{lin}}(8, S_3^4) < 16$).
2. **Vertex count of linear `r`-trees**:
   `looseHypertree_card_vertices_eq` and `expansionHypergraph_card_vertices_eq_of_isTree` show
   that every `r`-uniform loose hypertree (and every `r`-uniform tree expansion) with `k`
   hyperedges has `(r - 1) * k + 1` vertices.
3. **General linear hypertree lower bound via Steiner `2`-designs**:
   - `le_linearExtremalNumber_of_isLooseHypertree`,
     `le_linearExtremalNumber_real_of_isLooseHypertree`,
     `le_linearExtremalNumber_expansionHypergraph_of_isTree`, and
     `le_linearExtremalNumber_real_expansionHypergraph_of_isTree`:
     for `3 ≤ r`, `2 ≤ k`, `t = (r - 1)(k - 1) + 1`, `t ∣ n`, and any Steiner system $S(2, r, t)$,
     every `k`-edge linear `r`-tree $T_k^r$ satisfies
     $ex_r^{\mathrm{lin}}(n, T_k^r) \ge n(k - 1) / r$.
   - `linearExtremalNumber_starHypergraph_eq_of_isBIBD` and
     `linearExtremalNumber_starHypergraph_real_eq_of_isBIBD`:
     sharpness of the lower bound when $T_k^r = S_k^r$.
   - `linearExtremalNumber_starHypergraph_four_seven_mul_witness`:
     concrete intended-domain witness at `r = 3, k = 4, t = 7` via the Fano plane $S(2, 3, 7)$.

## Main declarations

- `Papers.arxiv_2601_17325.mul_card_edges_le_of_not_embeds_starHypergraph`,
  `Papers.arxiv_2601_17325.linearExtremalNumber_starHypergraph_le`,
  `Papers.arxiv_2601_17325.linearExtremalNumber_starHypergraph_real_le`,
  `Papers.arxiv_2601_17325.linearExtremalNumber_starHypergraph_four_le`,
  `Papers.arxiv_2601_17325.linearExtremalNumber_starHypergraph_four_real_le`
- `Papers.arxiv_2601_17325.mul_card_edges_eq_iff_forall_degree_eq_of_isLinear`,
  `Papers.arxiv_2601_17325.card_edges_real_eq_iff_forall_degree_eq_of_isLinear`,
  `Papers.arxiv_2601_17325.linearExtremalNumber_starHypergraph_eq_iff_exists_regular`,
  `Papers.arxiv_2601_17325.linearExtremalNumber_starHypergraph_real_eq_iff_exists_regular`,
  `Papers.arxiv_2601_17325.dvd_mul_sub_one_of_forall_degree_eq`,
  `Papers.arxiv_2601_17325.mul_le_card_sub_one_of_isLinear_of_forall_degree_eq`,
  `Papers.arxiv_2601_17325.exists_isLinear_forall_degree_eq_ten_four_three`,
  `Papers.arxiv_2601_17325.linearExtremalNumber_starHypergraph_four_three_ten`,
  `Papers.arxiv_2601_17325.not_exists_isLinear_forall_degree_eq_of_mul_lt`,
  `Papers.arxiv_2601_17325.not_exists_isLinear_forall_degree_eq_eight_three_four`,
  `Papers.arxiv_2601_17325.mul_linearExtremalNumber_starHypergraph_three_four_eight_lt`
- `Papers.arxiv_2601_17325.looseHypertree_card_vertices_eq`,
  `Papers.arxiv_2601_17325.expansionHypergraph_card_vertices_eq_of_isTree`
- `Papers.arxiv_2601_17325.le_linearExtremalNumber_of_isLooseHypertree`,
  `Papers.arxiv_2601_17325.le_linearExtremalNumber_real_of_isLooseHypertree`,
  `Papers.arxiv_2601_17325.le_linearExtremalNumber_expansionHypergraph_of_isTree`,
  `Papers.arxiv_2601_17325.le_linearExtremalNumber_real_expansionHypergraph_of_isTree`,
  `Papers.arxiv_2601_17325.linearExtremalNumber_starHypergraph_eq_of_isBIBD`,
  `Papers.arxiv_2601_17325.linearExtremalNumber_starHypergraph_real_eq_of_isBIBD`,
  `Papers.arxiv_2601_17325.linearExtremalNumber_starHypergraph_four_seven_mul_witness`

## Source correspondence

- `main.tex` (`arXiv:2601.17325v4`):
  - Section 2, Proposition 1 (lines 209–211) and Section 3 proof (lines 243–251):
    `mul_card_edges_le_of_not_embeds_starHypergraph`,
    `linearExtremalNumber_starHypergraph_le`,
    `linearExtremalNumber_starHypergraph_real_le`,
    `mul_card_edges_eq_iff_forall_degree_eq_of_isLinear`,
    `card_edges_real_eq_iff_forall_degree_eq_of_isLinear`,
    `linearExtremalNumber_starHypergraph_eq_iff_exists_regular`,
    `linearExtremalNumber_starHypergraph_real_eq_iff_exists_regular`,
    `dvd_mul_sub_one_of_forall_degree_eq`,
    `mul_le_card_sub_one_of_isLinear_of_forall_degree_eq`,
    `exists_isLinear_forall_degree_eq_ten_four_three`,
    `linearExtremalNumber_starHypergraph_four_three_ten`,
    `not_exists_isLinear_forall_degree_eq_of_mul_lt`,
    `not_exists_isLinear_forall_degree_eq_eight_three_four`,
    `mul_linearExtremalNumber_starHypergraph_three_four_eight_lt`.
  - Section 2, line 236 ($S_4^r$ upper bound):
    `linearExtremalNumber_starHypergraph_four_le`,
    `linearExtremalNumber_starHypergraph_four_real_le`.
  - Section 3, Claim (lines 268–270):
    `looseHypertree_card_vertices_eq`,
    `expansionHypergraph_card_vertices_eq_of_isTree`.
  - Section 2, Theorem 2 (lines 215–221) and Section 3 proof (lines 256–280):
    `le_linearExtremalNumber_of_isLooseHypertree`,
    `le_linearExtremalNumber_real_of_isLooseHypertree`,
    `le_linearExtremalNumber_expansionHypergraph_of_isTree`,
    `le_linearExtremalNumber_real_expansionHypergraph_of_isTree`,
    `linearExtremalNumber_starHypergraph_eq_of_isBIBD`,
    `linearExtremalNumber_starHypergraph_real_eq_of_isBIBD`,
    `linearExtremalNumber_starHypergraph_four_seven_mul_witness`.
-/

public section

namespace Papers.arxiv_2601_17325

open Finset SimpleGraph TauCeti TauCeti.UniformHypergraph

/-! ### 1. Linear Stars and `(k - 1)`-Regularity -/

section StarProposition

variable {r k : ℕ}

/-- In a linear `r`-uniform hypergraph `H` (`2 ≤ r`, `1 ≤ k`) on a finite vertex type `V` into
which `starHypergraph k r hr` does not embed, `r * #H.edges ≤ Fintype.card V * (k - 1)`. -/
theorem mul_card_edges_le_of_not_embeds_starHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    (hr : 2 ≤ r) (hk : 1 ≤ k) {H : UniformHypergraph r V} (hH : H.IsLinear)
    (hfree : ¬ (starHypergraph k r hr).Embeds H) :
    r * #H.edges ≤ Fintype.card V * (k - 1) := by
  have hdeg : ∀ v : V, H.degree v ≤ k - 1 := by
    intro v
    by_contra hgt
    exact hfree ((embeds_starHypergraph_iff hr hk hH).mpr ⟨v, by omega⟩)
  rw [← H.sum_degree_eq_mul_card_edges]
  calc ∑ v : V, H.degree v ≤ ∑ _v : V, (k - 1) := sum_le_sum fun v _ ↦ hdeg v
    _ = Fintype.card V * (k - 1) := by rw [sum_const, card_univ, smul_eq_mul]

/-- Natural-number upper bound on the linear Turán number of $S_k^r$: for `2 ≤ r`, `1 ≤ k`, and
every `n : ℕ`, `r * linearExtremalNumber (starHypergraph k r hr) n ≤ n * (k - 1)` and
`linearExtremalNumber (starHypergraph k r hr) n ≤ n * (k - 1) / r`. -/
theorem linearExtremalNumber_starHypergraph_le (hr : 2 ≤ r) (hk : 1 ≤ k) (n : ℕ) :
    r * linearExtremalNumber (starHypergraph k r hr) n ≤ n * (k - 1) ∧
      linearExtremalNumber (starHypergraph k r hr) n ≤ n * (k - 1) / r := by
  have hnot_empty : ¬ (starHypergraph k r hr).Embeds (empty r (Fin n)) := by
    rw [embeds_starHypergraph_iff hr hk isLinear_empty]
    simp only [degree_empty, not_exists, not_le]
    intro _
    omega
  rcases exists_isLinear_not_embeds_card_edges_eq_linearExtremalNumber hnot_empty with
    ⟨H, hlin, hfree, hEq⟩
  have hmul : r * linearExtremalNumber (starHypergraph k r hr) n ≤ n * (k - 1) := by
    rw [← hEq]
    simpa [Fintype.card_fin] using mul_card_edges_le_of_not_embeds_starHypergraph hr hk hlin hfree
  exact ⟨hmul, (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by simpa [mul_comm] using hmul)⟩

/-- Real-valued upper bound on the linear Turán number of $S_k^r$: for `2 ≤ r`, `1 ≤ k`, and every
`n : ℕ`, `(linearExtremalNumber (starHypergraph k r hr) n : ℝ) ≤ (n : ℝ) * ((k : ℝ) - 1) / r`. -/
theorem linearExtremalNumber_starHypergraph_real_le (hr : 2 ≤ r) (hk : 1 ≤ k) (n : ℕ) :
    (linearExtremalNumber (starHypergraph k r hr) n : ℝ) ≤ (n : ℝ) * ((k : ℝ) - 1) / r := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  rw [le_div_iff₀ hrpos]
  have hnat : r * linearExtremalNumber (starHypergraph k r hr) n ≤ n * (k - 1) :=
    (linearExtremalNumber_starHypergraph_le hr hk n).1
  have hreal : ((r : ℝ) * linearExtremalNumber (starHypergraph k r hr) n) ≤
      (n : ℝ) * ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_sub hk, Nat.cast_one] at hreal
  linarith

/-- Natural-number upper bound on the linear Turán number of the `4`-edge linear star $S_4^r$: for
`3 ≤ r` and every `n : ℕ`, `r * linearExtremalNumber (starHypergraph 4 r (by omega)) n ≤ 3 * n`
and `linearExtremalNumber (starHypergraph 4 r (by omega)) n ≤ 3 * n / r`. -/
theorem linearExtremalNumber_starHypergraph_four_le (hr : 3 ≤ r) (n : ℕ) :
    r * linearExtremalNumber (starHypergraph 4 r (by omega)) n ≤ 3 * n ∧
      linearExtremalNumber (starHypergraph 4 r (by omega)) n ≤ 3 * n / r := by
  have h := linearExtremalNumber_starHypergraph_le (by omega : 2 ≤ r) (by decide : 1 ≤ 4) n
  simpa [mul_comm] using h

/-- Real-valued upper bound on the linear Turán number of the `4`-edge linear star $S_4^r$: for
`3 ≤ r` and every `n : ℕ`,
`(linearExtremalNumber (starHypergraph 4 r (by omega)) n : ℝ) ≤ 3 * (n : ℝ) / r`. -/
theorem linearExtremalNumber_starHypergraph_four_real_le (hr : 3 ≤ r) (n : ℕ) :
    (linearExtremalNumber (starHypergraph 4 r (by omega)) n : ℝ) ≤ 3 * (n : ℝ) / r := by
  calc (linearExtremalNumber (starHypergraph 4 r (by omega)) n : ℝ)
      ≤ (n : ℝ) * (((4 : ℕ) : ℝ) - 1) / r :=
        linearExtremalNumber_starHypergraph_real_le (by omega : 2 ≤ r) (by decide : 1 ≤ 4) n
    _ = 3 * (n : ℝ) / r := by push_cast; ring

/-- A linear `r`-uniform hypergraph `H` (`2 ≤ r`, `1 ≤ k`) on a finite vertex type `V` omits
`starHypergraph k r hr` and satisfies `r * #H.edges = Fintype.card V * (k - 1)` if and only if
every vertex of `H` has degree `k - 1`. -/
theorem mul_card_edges_eq_iff_forall_degree_eq_of_isLinear {V : Type*} [Fintype V] [DecidableEq V]
    (hr : 2 ≤ r) (hk : 1 ≤ k) {H : UniformHypergraph r V} (hH : H.IsLinear) :
    (¬ (starHypergraph k r hr).Embeds H ∧ r * #H.edges = Fintype.card V * (k - 1)) ↔
      ∀ v : V, H.degree v = k - 1 := by
  constructor
  · rintro ⟨hfree, hEq⟩ v
    have hdeg_le : ∀ w : V, H.degree w ≤ k - 1 := fun w ↦ by
      by_contra hgt
      exact hfree ((embeds_starHypergraph_iff hr hk hH).mpr ⟨w, by omega⟩)
    have hsum : ∑ w : V, H.degree w = ∑ _w : V, (k - 1) := by
      rw [H.sum_degree_eq_mul_card_edges, hEq, sum_const, card_univ, smul_eq_mul]
    exact (Finset.sum_eq_sum_iff_of_le (fun w _ ↦ hdeg_le w)).mp hsum v (mem_univ v)
  · intro hreg
    refine ⟨?_, ?_⟩
    · rw [embeds_starHypergraph_iff hr hk hH]
      rintro ⟨v, hv⟩
      have hv' := hreg v
      omega
    · rw [← H.sum_degree_eq_mul_card_edges]
      calc ∑ v : V, H.degree v = ∑ _v : V, (k - 1) := sum_congr rfl fun v _ ↦ hreg v
        _ = Fintype.card V * (k - 1) := by rw [sum_const, card_univ, smul_eq_mul]

/-- Real-valued host equality characterization for $S_k^r$: a linear `r`-uniform hypergraph `H`
(`2 ≤ r`, `1 ≤ k`) on a finite vertex type `V` omits `starHypergraph k r hr` and satisfies
`(#H.edges : ℝ) = (Fintype.card V : ℝ) * ((k : ℝ) - 1) / r` if and only if every vertex of `H` has
degree `k - 1`. -/
theorem card_edges_real_eq_iff_forall_degree_eq_of_isLinear {V : Type*} [Fintype V] [DecidableEq V]
    (hr : 2 ≤ r) (hk : 1 ≤ k) {H : UniformHypergraph r V} (hH : H.IsLinear) :
    (¬ (starHypergraph k r hr).Embeds H ∧
        (#H.edges : ℝ) = (Fintype.card V : ℝ) * ((k : ℝ) - 1) / r) ↔
      ∀ v : V, H.degree v = k - 1 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  have heq_iff :
      (#H.edges : ℝ) = (Fintype.card V : ℝ) * ((k : ℝ) - 1) / r ↔
        r * #H.edges = Fintype.card V * (k - 1) := by
    rw [eq_div_iff hrpos.ne', ← hk_cast, mul_comm (#H.edges : ℝ) (r : ℝ)]
    norm_cast
  rw [heq_iff]
  exact mul_card_edges_eq_iff_forall_degree_eq_of_isLinear hr hk hH

/-- Natural-number extremal equality characterization for $S_k^r$: for `2 ≤ r`, `1 ≤ k`, and
`n : ℕ`, `r * linearExtremalNumber (starHypergraph k r hr) n = n * (k - 1)` holds if and only if
there exists a `(k - 1)`-regular linear `r`-uniform hypergraph on `Fin n`. -/
theorem linearExtremalNumber_starHypergraph_eq_iff_exists_regular (hr : 2 ≤ r) (hk : 1 ≤ k)
    (n : ℕ) :
    r * linearExtremalNumber (starHypergraph k r hr) n = n * (k - 1) ↔
      ∃ H : UniformHypergraph r (Fin n), H.IsLinear ∧ ∀ v : Fin n, H.degree v = k - 1 := by
  constructor
  · intro hEq
    have hnot_empty : ¬ (starHypergraph k r hr).Embeds (empty r (Fin n)) := by
      rw [embeds_starHypergraph_iff hr hk isLinear_empty]
      simp only [degree_empty, not_exists, not_le]
      intro _
      omega
    rcases exists_isLinear_not_embeds_card_edges_eq_linearExtremalNumber hnot_empty with
      ⟨H, hlin, hfree, hcard⟩
    refine ⟨H, hlin,
      (mul_card_edges_eq_iff_forall_degree_eq_of_isLinear hr hk hlin).mp ⟨hfree, ?_⟩⟩
    simpa [Fintype.card_fin, hcard] using hEq
  · rintro ⟨H, hlin, hreg⟩
    obtain ⟨hfree, hmul⟩ :=
      (mul_card_edges_eq_iff_forall_degree_eq_of_isLinear hr hk hlin).mpr hreg
    have hle_turan := card_edges_le_linearExtremalNumber hfree hlin
    have hup := (linearExtremalNumber_starHypergraph_le hr hk n).1
    have hmul' : r * #H.edges = n * (k - 1) := by simpa [Fintype.card_fin] using hmul
    have hlow : n * (k - 1) ≤ r * linearExtremalNumber (starHypergraph k r hr) n := by
      rw [← hmul']
      exact Nat.mul_le_mul_left r hle_turan
    exact le_antisymm hup hlow

/-- Real-valued extremal equality characterization for $S_k^r$: for `2 ≤ r`, `1 ≤ k`, and `n : ℕ`,
`(linearExtremalNumber (starHypergraph k r hr) n : ℝ) = (n : ℝ) * ((k : ℝ) - 1) / r` holds if
and only if there exists a `(k - 1)`-regular linear `r`-uniform hypergraph on `Fin n`. -/
theorem linearExtremalNumber_starHypergraph_real_eq_iff_exists_regular (hr : 2 ≤ r) (hk : 1 ≤ k)
    (n : ℕ) :
    (linearExtremalNumber (starHypergraph k r hr) n : ℝ) = (n : ℝ) * ((k : ℝ) - 1) / r ↔
      ∃ H : UniformHypergraph r (Fin n), H.IsLinear ∧ ∀ v : Fin n, H.degree v = k - 1 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  rw [eq_div_iff hrpos.ne', ← hk_cast]
  have hreal_iff :
      (linearExtremalNumber (starHypergraph k r hr) n : ℝ) * (r : ℝ) =
        (n : ℝ) * ((k - 1 : ℕ) : ℝ) ↔
      r * linearExtremalNumber (starHypergraph k r hr) n = n * (k - 1) := by
    rw [mul_comm (linearExtremalNumber (starHypergraph k r hr) n : ℝ) (r : ℝ)]
    norm_cast
  exact hreal_iff.trans (linearExtremalNumber_starHypergraph_eq_iff_exists_regular hr hk n)

/-- Every `(k - 1)`-regular `r`-uniform hypergraph on a finite vertex type `V` satisfies
`r ∣ Fintype.card V * (k - 1)`. -/
theorem dvd_mul_sub_one_of_forall_degree_eq {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} (hreg : ∀ v : V, H.degree v = k - 1) :
    r ∣ Fintype.card V * (k - 1) := by
  refine ⟨#H.edges, ?_⟩
  rw [← H.sum_degree_eq_mul_card_edges]
  calc Fintype.card V * (k - 1) = ∑ _v : V, (k - 1) := by rw [sum_const, card_univ, smul_eq_mul]
    _ = ∑ v : V, H.degree v := sum_congr rfl fun v _ ↦ (hreg v).symm

/-- Every `(k - 1)`-regular linear `r`-uniform hypergraph on a nonempty finite vertex type `V`
satisfies `(k - 1) * (r - 1) ≤ Fintype.card V - 1`. -/
theorem mul_le_card_sub_one_of_isLinear_of_forall_degree_eq {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {H : UniformHypergraph r V} (hH : H.IsLinear)
    (hreg : ∀ v : V, H.degree v = k - 1) :
    (k - 1) * (r - 1) ≤ Fintype.card V - 1 := by
  by_cases hr : 2 ≤ r
  · have hct : ∀ m : ℕ, 2 * m.choose 2 = m * (m - 1) := fun m ↦ by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
    have hhand : r * #H.edges = Fintype.card V * (k - 1) := by
      rw [← H.sum_degree_eq_mul_card_edges]
      calc ∑ v : V, H.degree v = ∑ _v : V, (k - 1) := sum_congr rfl fun v _ ↦ hreg v
        _ = Fintype.card V * (k - 1) := by rw [sum_const, card_univ, smul_eq_mul]
    have hpair : #H.edges * r.choose 2 ≤ (Fintype.card V).choose 2 :=
      hH.card_edges_mul_choose_two_le
    have h2 : Fintype.card V * ((k - 1) * (r - 1)) ≤ Fintype.card V * (Fintype.card V - 1) := by
      calc Fintype.card V * ((k - 1) * (r - 1))
          = (Fintype.card V * (k - 1)) * (r - 1) := by ring
        _ = (r * #H.edges) * (r - 1) := by rw [hhand]
        _ = #H.edges * (r * (r - 1)) := by ring
        _ = 2 * (#H.edges * r.choose 2) := by rw [← hct r]; ring
        _ ≤ 2 * (Fintype.card V).choose 2 := Nat.mul_le_mul_left 2 hpair
        _ = Fintype.card V * (Fintype.card V - 1) := hct (Fintype.card V)
    exact Nat.le_of_mul_le_mul_left h2 Fintype.card_pos
  · have hr1 : r - 1 = 0 := by omega
    rw [hr1, mul_zero]
    exact Nat.zero_le _

private def desarguesRawBlocks : List (List (Fin 10)) :=
  [[0, 1, 4], [0, 2, 5], [0, 3, 6], [1, 2, 7], [1, 3, 8],
   [2, 3, 9], [4, 5, 7], [4, 6, 8], [5, 6, 9], [7, 8, 9]]

private lemma desarguesRawBlocks_def :
    desarguesRawBlocks =
      ([[0, 1, 4], [0, 2, 5], [0, 3, 6], [1, 2, 7], [1, 3, 8],
        [2, 3, 9], [4, 5, 7], [4, 6, 8], [5, 6, 9], [7, 8, 9]] : List (List (Fin 10))) := by
  rfl

private lemma desarguesRawBlocks_nodup : desarguesRawBlocks.Nodup := by
  rw [desarguesRawBlocks_def]
  decide

private lemma desarguesRawBlocks_nodup_len :
    ∀ L ∈ desarguesRawBlocks, L.Nodup ∧ L.length = 3 := by
  rw [desarguesRawBlocks_def]
  decide

private lemma desarguesRawBlocks_pair_le_one :
    ∀ x y : Fin 10, x ≠ y →
      (desarguesRawBlocks.filter (fun L ↦ decide (x ∈ L ∧ y ∈ L))).length ≤ 1 := by
  rw [desarguesRawBlocks_def]
  decide

private lemma desarguesRawBlocks_deg_count :
    ∀ v : Fin 10, (desarguesRawBlocks.filter (fun L ↦ decide (v ∈ L))).length = 3 := by
  rw [desarguesRawBlocks_def]
  decide

private lemma desarguesRawBlocks_eq_of_pair {L₁ L₂ : List (Fin 10)} {x y : Fin 10}
    (hL₁ : L₁ ∈ desarguesRawBlocks) (hL₂ : L₂ ∈ desarguesRawBlocks) (hxy : x ≠ y)
    (hx₁ : x ∈ L₁) (hy₁ : y ∈ L₁) (hx₂ : x ∈ L₂) (hy₂ : y ∈ L₂) : L₁ = L₂ := by
  have hlen := desarguesRawBlocks_pair_le_one x y hxy
  have h1 : L₁ ∈ desarguesRawBlocks.filter (fun L ↦ decide (x ∈ L ∧ y ∈ L)) :=
    List.mem_filter.mpr ⟨hL₁, decide_eq_true ⟨hx₁, hy₁⟩⟩
  have h2 : L₂ ∈ desarguesRawBlocks.filter (fun L ↦ decide (x ∈ L ∧ y ∈ L)) :=
    List.mem_filter.mpr ⟨hL₂, decide_eq_true ⟨hx₂, hy₂⟩⟩
  cases hF : desarguesRawBlocks.filter (fun L ↦ decide (x ∈ L ∧ y ∈ L)) with
  | nil =>
    rw [hF] at h1
    simp at h1
  | cons a t =>
    cases t with
    | nil =>
      rw [hF] at h1 h2
      simp only [List.mem_singleton] at h1 h2
      exact h1.trans h2.symm
    | cons b t' =>
      rw [hF] at hlen
      simp at hlen

private lemma desarguesRawBlocks_toFinset_injOn :
    ∀ L₁ ∈ desarguesRawBlocks, ∀ L₂ ∈ desarguesRawBlocks,
      L₁.toFinset = L₂.toFinset → L₁ = L₂ := by
  intro L₁ hL₁ L₂ hL₂ hEq
  obtain ⟨hnodup, hlen⟩ := desarguesRawBlocks_nodup_len L₁ hL₁
  rcases L₁ with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at hlen
  · simp at hlen
  · have hab : a ≠ b := by
      intro h; subst h
      simp at hnodup
    have ha1 : a ∈ a :: b :: t := by simp
    have hb1 : b ∈ a :: b :: t := by simp
    have ha2 : a ∈ L₂ := List.mem_toFinset.mp (hEq ▸ List.mem_toFinset.mpr ha1)
    have hb2 : b ∈ L₂ := List.mem_toFinset.mp (hEq ▸ List.mem_toFinset.mpr hb1)
    exact desarguesRawBlocks_eq_of_pair hL₁ hL₂ hab ha1 hb1 ha2 hb2

private def desarguesHypergraph : UniformHypergraph 3 (Fin 10) where
  edges := (desarguesRawBlocks.map List.toFinset).toFinset
  edge_card e he := by
    rw [List.mem_toFinset, List.mem_map] at he
    rcases he with ⟨L, hL, rfl⟩
    obtain ⟨hnodup, hlen⟩ := desarguesRawBlocks_nodup_len L hL
    rw [List.toFinset_card_of_nodup hnodup, hlen]

private lemma isLinear_desarguesHypergraph : desarguesHypergraph.IsLinear := by
  rw [isLinear_iff_forall_ne_not_mem_both]
  intro e₁ he₁ e₂ he₂ hne u v huv ⟨hu₁, hv₁, hu₂, hv₂⟩
  change e₁ ∈ (desarguesRawBlocks.map List.toFinset).toFinset at he₁
  change e₂ ∈ (desarguesRawBlocks.map List.toFinset).toFinset at he₂
  rw [List.mem_toFinset, List.mem_map] at he₁ he₂
  rcases he₁ with ⟨L₁, hL₁, rfl⟩
  rcases he₂ with ⟨L₂, hL₂, rfl⟩
  have hEq : L₁ = L₂ := desarguesRawBlocks_eq_of_pair hL₁ hL₂ huv
    (List.mem_toFinset.mp hu₁) (List.mem_toFinset.mp hv₁)
    (List.mem_toFinset.mp hu₂) (List.mem_toFinset.mp hv₂)
  exact hne (congrArg List.toFinset hEq)

private lemma degree_desarguesHypergraph (v : Fin 10) :
    desarguesHypergraph.degree v = 4 - 1 := by
  let incL := desarguesRawBlocks.filter (fun L ↦ decide (v ∈ L))
  have hinc_eq : desarguesHypergraph.incEdges v = (incL.map List.toFinset).toFinset := by
    ext e
    rw [mem_incEdges_iff]
    change e ∈ (desarguesRawBlocks.map List.toFinset).toFinset ∧ v ∈ e ↔
      e ∈ (incL.map List.toFinset).toFinset
    rw [List.mem_toFinset, List.mem_map, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨⟨L, hL, rfl⟩, hv⟩
      exact ⟨L, List.mem_filter.mpr ⟨hL, decide_eq_true (List.mem_toFinset.mp hv)⟩, rfl⟩
    · rintro ⟨L, hL, rfl⟩
      rcases List.mem_filter.mp hL with ⟨hL_mem, hvL⟩
      exact ⟨⟨L, hL_mem, rfl⟩, List.mem_toFinset.mpr (of_decide_eq_true hvL)⟩
  have hnodup_inc : (incL.map List.toFinset).Nodup := by
    refine (desarguesRawBlocks_nodup.filter _).map_on ?_
    intro L₁ hL₁ L₂ hL₂ hEq
    exact desarguesRawBlocks_toFinset_injOn
      L₁ (List.mem_filter.mp hL₁).1 L₂ (List.mem_filter.mp hL₂).1 hEq
  rw [degree_def, hinc_eq, List.toFinset_card_of_nodup hnodup_inc, List.length_map]
  exact desarguesRawBlocks_deg_count v

/-- The Desargues `(10_3)`-configuration satisfies both necessary conditions `3 ∣ 10 * (4 - 1)`
and `(4 - 1) * (3 - 1) ≤ 10 - 1` while realizing a `3`-regular linear `3`-uniform hypergraph on
`Fin 10`. -/
theorem exists_isLinear_forall_degree_eq_ten_four_three :
    3 ∣ 10 * (4 - 1) ∧ (4 - 1) * (3 - 1) ≤ 10 - 1 ∧
      ∃ H : UniformHypergraph 3 (Fin 10), H.IsLinear ∧ ∀ v : Fin 10, H.degree v = 4 - 1 :=
  ⟨by decide, by decide,
    ⟨desarguesHypergraph, isLinear_desarguesHypergraph, degree_desarguesHypergraph⟩⟩

/-- Exact linear Turán number of $S_4^3$ on `10` vertices:
`linearExtremalNumber (starHypergraph 4 3 (by decide)) 10 = 10`. -/
theorem linearExtremalNumber_starHypergraph_four_three_ten :
    linearExtremalNumber (starHypergraph 4 3 (by decide)) 10 = 10 := by
  have hEq : 3 * linearExtremalNumber (starHypergraph 4 3 (by decide)) 10 = 10 * (4 - 1) :=
    (linearExtremalNumber_starHypergraph_eq_iff_exists_regular (r := 3) (k := 4)
      (by decide) (by decide) 10).mpr exists_isLinear_forall_degree_eq_ten_four_three.2.2
  omega

/-- Blocking-set nonexistence criterion for `(k - 1)`-regular linear `r`-uniform hypergraphs: if
`2 ≤ r`, `2 ≤ k`, `0 < n`, and `n * (k - 1) < r * (1 + r * (k - 2))`, then no `(k - 1)`-regular
linear `r`-uniform hypergraph exists on `Fin n`. -/
theorem not_exists_isLinear_forall_degree_eq_of_mul_lt {r k n : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hn : 0 < n) (hgt : n * (k - 1) < r * (1 + r * (k - 2))) :
    ¬ ∃ H : UniformHypergraph r (Fin n), H.IsLinear ∧ ∀ v : Fin n, H.degree v = k - 1 := by
  rintro ⟨H, hlin, hreg⟩
  have hhand : r * #H.edges = n * (k - 1) := by
    rw [← H.sum_degree_eq_mul_card_edges]
    calc ∑ v : Fin n, H.degree v = ∑ _v : Fin n, (k - 1) := sum_congr rfl fun v _ ↦ hreg v
      _ = n * (k - 1) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hedge_pos : 0 < #H.edges := by
    by_contra h0
    have hcard0 : #H.edges = 0 := by omega
    rw [hcard0, mul_zero] at hhand
    have hmul0 : 0 < n * (k - 1) := Nat.mul_pos hn (by omega)
    omega
  obtain ⟨e, he⟩ := card_pos.mp hedge_pos
  let S : Finset (Finset (Fin n)) := e.biUnion fun v ↦ (H.incEdges v).erase e
  have hdisj : (e : Set (Fin n)).PairwiseDisjoint (fun v ↦ (H.incEdges v).erase e) := by
    intro v₁ hv₁ v₂ hv₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    rcases mem_erase.mp hf₁ with ⟨hfne, hfinc₁⟩
    rcases mem_erase.mp hf₂ with ⟨_, hfinc₂⟩
    rcases mem_incEdges_iff.mp hfinc₁ with ⟨hfH, hv₁f⟩
    rcases mem_incEdges_iff.mp hfinc₂ with ⟨_, hv₂f⟩
    exact hfne (hlin.eq_of_pair_subset hfH he hne hv₁f hv₂f hv₁ hv₂)
  have hS_card : #S = r * (k - 2) := by
    rw [card_biUnion hdisj]
    have hterm : ∀ v ∈ e, #((H.incEdges v).erase e) = k - 2 := fun v hv ↦ by
      rw [card_erase_of_mem (mem_incEdges_iff.mpr ⟨he, hv⟩), ← degree_def, hreg v]
      omega
    calc ∑ v ∈ e, #((H.incEdges v).erase e) = ∑ _v ∈ e, (k - 2) := sum_congr rfl hterm
      _ = #e * (k - 2) := by rw [sum_const, smul_eq_mul]
      _ = r * (k - 2) := by rw [H.edge_card e he]
  have he_not_S : e ∉ S := by
    simp only [S, mem_biUnion, mem_erase, not_exists, not_and]
    intro _ _ hne _
    exact hne rfl
  have hsub : insert e S ⊆ H.edges := by
    intro f hf
    rcases mem_insert.mp hf with rfl | hfS
    · exact he
    · rcases mem_biUnion.mp hfS with ⟨_, _, hf_er⟩
      exact (mem_incEdges_iff.mp (mem_erase.mp hf_er).2).1
  have hcard_le : 1 + r * (k - 2) ≤ #H.edges := by
    calc 1 + r * (k - 2) = #S + 1 := by rw [hS_card, add_comm]
      _ = #(insert e S) := (card_insert_of_notMem he_not_S).symm
      _ ≤ #H.edges := card_le_card hsub
  have hlt_edges : #H.edges < 1 + r * (k - 2) :=
    (Nat.mul_lt_mul_left (by omega : 0 < r)).mp (by rw [hhand]; exact hgt)
  omega

/-- Sharp witness showing that the necessary conditions `4 ∣ 8 * (3 - 1)` and
`(3 - 1) * (4 - 1) ≤ 8 - 1` are not sufficient: no `2`-regular linear `4`-uniform hypergraph
exists on `Fin 8`. -/
theorem not_exists_isLinear_forall_degree_eq_eight_three_four :
    4 ∣ 8 * (3 - 1) ∧ (3 - 1) * (4 - 1) ≤ 8 - 1 ∧
      ¬ ∃ H : UniformHypergraph 4 (Fin 8), H.IsLinear ∧ ∀ v : Fin 8, H.degree v = 3 - 1 :=
  ⟨by decide, by decide,
    not_exists_isLinear_forall_degree_eq_of_mul_lt (r := 4) (k := 3) (n := 8)
      (by decide) (by decide) (by decide) (by decide)⟩

/-- Strict upper bound `4 * linearExtremalNumber (starHypergraph 3 4 (by decide)) 8 < 8 * (3 - 1)`
for `(n, k, r) = (8, 3, 4)`. -/
theorem mul_linearExtremalNumber_starHypergraph_three_four_eight_lt :
    4 * linearExtremalNumber (starHypergraph 3 4 (by decide)) 8 < 8 * (3 - 1) := by
  have hle : 4 * linearExtremalNumber (starHypergraph 3 4 (by decide)) 8 ≤ 8 * (3 - 1) :=
    (linearExtremalNumber_starHypergraph_le (r := 4) (k := 3) (by decide) (by decide) 8).1
  have hne : 4 * linearExtremalNumber (starHypergraph 3 4 (by decide)) 8 ≠ 8 * (3 - 1) := by
    intro hEq
    exact not_exists_isLinear_forall_degree_eq_eight_three_four.2.2
      ((linearExtremalNumber_starHypergraph_eq_iff_exists_regular (r := 4) (k := 3)
        (by decide) (by decide) 8).mp hEq)
  omega

end StarProposition

/-! ### 2. Vertex Count of Linear `r`-Trees and General Steiner Lower Bound -/

section LooseTreeAndLowerBound

/-- Every `r`-uniform loose hypertree (`1 ≤ r`) on a finite vertex type `W` with `k` hyperedges
has `(r - 1) * k + 1` vertices. -/
theorem looseHypertree_card_vertices_eq {r k : ℕ} {W : Type*} [Fintype W] (hr : 1 ≤ r)
    {T : UniformHypergraph r W} (hT : T.IsLooseHypertree) (hk : #T.edges = k) :
    Fintype.card W = (r - 1) * k + 1 := by
  have h1 := hT.one_add_mul_card_edges hr
  rw [hk] at h1
  omega

/-- For `2 ≤ r` and any simple tree `G` on a finite vertex type `U` with `k` edges, the vertex type
`U ⊕ G.edgeSet × Fin (r - 2)` of the `r`-uniform tree expansion `expansionHypergraph G r hr` has
cardinality `(r - 1) * k + 1`. -/
theorem expansionHypergraph_card_vertices_eq_of_isTree {r k : ℕ} {U : Type*} [Fintype U]
    {G : SimpleGraph U} [DecidableRel G.Adj] (hr : 2 ≤ r) (hG : G.IsTree)
    (hk : Fintype.card G.edgeSet = k) :
    Fintype.card (U ⊕ G.edgeSet × Fin (r - 2)) = (r - 1) * k + 1 := by
  classical
  exact looseHypertree_card_vertices_eq (by omega : 1 ≤ r)
    (isLooseHypertree_expansionHypergraph (hr := hr) hG)
    ((card_edges_expansionHypergraph G r hr).trans hk)

private noncomputable def disjointBIBDEquiv {t n : ℕ} (htn : t ∣ n) :
    Fin (n / t) × Fin t ≃ Fin n :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.div_mul_cancel htn)

private noncomputable def disjointBIBDCopies {r t n : ℕ} (htn : t ∣ n)
    {B : Finset (Finset (Fin t))} (hB : B.IsBIBD t r 1) :
    UniformHypergraph r (Fin n) :=
  (disjointCopies (n / t) (ofBIBD hB)).mapEquiv (disjointBIBDEquiv htn)

private lemma isLinear_and_card_edges_of_isBIBD_div {r k t n : ℕ} (hr : 2 ≤ r)
    (ht : t = (r - 1) * (k - 1) + 1) (htn : t ∣ n)
    {B : Finset (Finset (Fin t))} (hB : B.IsBIBD t r 1) :
    let H := disjointBIBDCopies htn hB
    H.IsLinear ∧ r * #H.edges = n * (k - 1) ∧ #H.edges = n * (k - 1) / r := by
  intro H
  let q := n / t
  let G : UniformHypergraph r (Fin t) := ofBIBD hB
  let φ : Fin q × Fin t ≃ Fin n := disjointBIBDEquiv htn
  have hGlin : G.IsLinear := isLinear_ofBIBD hB
  have hHlin : H.IsLinear := (isLinear_mapEquiv φ (disjointCopies q G)).mpr (hGlin.disjointCopies q)
  have hG_edges_mul := card_edges_ofBIBD_mul_choose hB
  have hG_edges_eq : r * #G.edges = t * (k - 1) := by
    have h2 : 2 * (#G.edges * r.choose 2) = 2 * t.choose 2 := congrArg (2 * ·) hG_edges_mul
    have hct : ∀ m : ℕ, 2 * m.choose 2 = m * (m - 1) := fun m ↦ by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
    rw [← mul_assoc, mul_comm 2 #G.edges, mul_assoc, hct r, hct t] at h2
    have ht1 : t - 1 = (r - 1) * (k - 1) := by omega
    rw [ht1] at h2
    have hmul : (#G.edges * r) * (r - 1) = (t * (k - 1)) * (r - 1) := by
      calc (#G.edges * r) * (r - 1) = #G.edges * (r * (r - 1)) := by ring
        _ = t * ((r - 1) * (k - 1)) := h2
        _ = (t * (k - 1)) * (r - 1) := by ring
    have hr1 : 0 < r - 1 := by omega
    rw [mul_comm r #G.edges]
    exact Nat.eq_of_mul_eq_mul_right hr1 hmul
  have hH_edges : #H.edges = q * #G.edges := by
    rw [show H = (disjointCopies q G).mapEquiv φ from rfl,
      card_edges_mapEquiv, card_edges_disjointCopies (by omega : 1 ≤ r)]
  have hmul_eq : r * #H.edges = n * (k - 1) := by
    calc r * #H.edges = r * (q * #G.edges) := by rw [hH_edges]
      _ = q * (r * #G.edges) := by ring
      _ = q * (t * (k - 1)) := by rw [hG_edges_eq]
      _ = (q * t) * (k - 1) := by ring
      _ = n * (k - 1) := by rw [Nat.div_mul_cancel htn]
  refine ⟨hHlin, hmul_eq, ?_⟩
  rw [← hmul_eq, Nat.mul_div_right _ (by omega : 0 < r)]

private lemma not_embeds_of_isLooseHypertree_of_isBIBD {r k t n : ℕ} {W : Type*} [Finite W]
    (hr : 2 ≤ r) (hk : 1 ≤ k) (ht : t = (r - 1) * (k - 1) + 1) (htn : t ∣ n)
    {B : Finset (Finset (Fin t))} (hB : B.IsBIBD t r 1)
    {T : UniformHypergraph r W} (hT : T.IsLooseHypertree) (hk_edges : #T.edges = k) :
    ¬ T.Embeds (disjointBIBDCopies htn hB) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let q := n / t
  let G : UniformHypergraph r (Fin t) := ofBIBD hB
  let φ : Fin q × Fin t ≃ Fin n := disjointBIBDEquiv htn
  intro hemb
  have hW_card : Fintype.card W = (r - 1) * k + 1 :=
    looseHypertree_card_vertices_eq (by omega : 1 ≤ r) hT hk_edges
  rcases Nat.eq_zero_or_pos q with hq0 | hqpos
  · have hn0 : n = 0 := by
      rw [← Nat.div_mul_cancel htn, show n / t = 0 from hq0, zero_mul]
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    have hle := Fintype.card_le_of_injective f (isEmbed_iff.mp hf).1
    rw [hn0, Fintype.card_fin, hW_card] at hle
    omega
  · have hemb_dc : T.Embeds (disjointCopies q G) := by
      rcases embeds_iff.mp hemb with ⟨f, hf⟩
      exact (((((disjointCopies q G).isoMapEquiv φ).symm).isInducedEmbed.isEmbed).comp hf).embeds
    have hemb_G : T.Embeds G :=
      (IsLooseHypertree.embeds_disjointCopies_iff (by omega : 1 ≤ r) hqpos hT).mp hemb_dc
    rcases embeds_iff.mp hemb_G with ⟨f, hf⟩
    have hle := Fintype.card_le_of_injective f (isEmbed_iff.mp hf).1
    rw [Fintype.card_fin] at hle
    have hmul_eq : (r - 1) * k = (r - 1) * (k - 1) + (r - 1) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      simp only [Nat.add_sub_cancel_left]
      ring
    rw [hW_card, hmul_eq, ht] at hle
    omega

/-- Natural-number lower bound on the linear Turán number of any `r`-uniform loose hypertree: for
`3 ≤ r`, `2 ≤ k`, `(r - 1) * (k - 1) + 1 ∣ n`, and any Steiner system
$S(2, r, (r - 1)(k - 1) + 1)$, every `r`-uniform loose hypertree `T` on `W` with `k` hyperedges
satisfies `n * (k - 1) / r ≤ linearExtremalNumber T n` and
`n * (k - 1) ≤ r * linearExtremalNumber T n`. -/
theorem le_linearExtremalNumber_of_isLooseHypertree {r k n : ℕ} {W : Type*} [Fintype W]
    (hr : 3 ≤ r) (hk : 2 ≤ k) (htn : (r - 1) * (k - 1) + 1 ∣ n)
    (hS : ∃ B : Finset (Finset (Fin ((r - 1) * (k - 1) + 1))),
      B.IsBIBD ((r - 1) * (k - 1) + 1) r 1)
    {T : UniformHypergraph r W} (hT : T.IsLooseHypertree) (hT_edges : #T.edges = k) :
    n * (k - 1) / r ≤ linearExtremalNumber T n ∧
      n * (k - 1) ≤ r * linearExtremalNumber T n := by
  rcases hS with ⟨B, hB⟩
  let H := disjointBIBDCopies htn hB
  obtain ⟨hHlin, hmul, hcard⟩ :=
    isLinear_and_card_edges_of_isBIBD_div (by omega : 2 ≤ r) rfl htn hB
  have hfree : ¬ T.Embeds H :=
    not_embeds_of_isLooseHypertree_of_isBIBD (by omega : 2 ≤ r) (by omega : 1 ≤ k) rfl htn hB
      hT hT_edges
  have hle : #H.edges ≤ linearExtremalNumber T n :=
    le_linearExtremalNumber_of_exists ⟨H, hHlin, hfree, le_rfl⟩
  refine ⟨hcard ▸ hle, ?_⟩
  rw [← hmul]
  exact Nat.mul_le_mul_left r hle

/-- Real-valued lower bound on the linear Turán number of any `r`-uniform loose hypertree: for
`3 ≤ r`, `2 ≤ k`, `(r - 1) * (k - 1) + 1 ∣ n`, and any Steiner system
$S(2, r, (r - 1)(k - 1) + 1)$, every `r`-uniform loose hypertree `T` on `W` with `k` hyperedges
satisfies `(n : ℝ) * ((k : ℝ) - 1) / r ≤ (linearExtremalNumber T n : ℝ)`. -/
theorem le_linearExtremalNumber_real_of_isLooseHypertree {r k n : ℕ} {W : Type*} [Fintype W]
    (hr : 3 ≤ r) (hk : 2 ≤ k) (htn : (r - 1) * (k - 1) + 1 ∣ n)
    (hS : ∃ B : Finset (Finset (Fin ((r - 1) * (k - 1) + 1))),
      B.IsBIBD ((r - 1) * (k - 1) + 1) r 1)
    {T : UniformHypergraph r W} (hT : T.IsLooseHypertree) (hT_edges : #T.edges = k) :
    (n : ℝ) * ((k : ℝ) - 1) / r ≤ (linearExtremalNumber T n : ℝ) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  rw [div_le_iff₀ hrpos]
  have hnat : n * (k - 1) ≤ r * linearExtremalNumber T n :=
    (le_linearExtremalNumber_of_isLooseHypertree hr hk htn hS hT hT_edges).2
  have hreal : (n : ℝ) * ((k - 1 : ℕ) : ℝ) ≤
      (linearExtremalNumber T n : ℝ) * (r : ℝ) := by
    rw [mul_comm (linearExtremalNumber T n : ℝ) (r : ℝ)]
    exact_mod_cast hnat
  rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hreal

/-- Natural-number lower bound on the linear Turán number of the `r`-uniform expansion of any
`k`-edge simple tree `G`: for `3 ≤ r`, `2 ≤ k`, `(r - 1) * (k - 1) + 1 ∣ n`, and any Steiner
system $S(2, r, (r - 1)(k - 1) + 1)$,
`n * (k - 1) / r ≤ linearExtremalNumber (expansionHypergraph G r (by omega)) n` and
`n * (k - 1) ≤ r * linearExtremalNumber (expansionHypergraph G r (by omega)) n`. -/
theorem le_linearExtremalNumber_expansionHypergraph_of_isTree {r k n : ℕ} {U : Type*}
    [Fintype U] [DecidableEq U] {G : SimpleGraph U} [DecidableRel G.Adj]
    (hr : 3 ≤ r) (hk : 2 ≤ k) (htn : (r - 1) * (k - 1) + 1 ∣ n)
    (hS : ∃ B : Finset (Finset (Fin ((r - 1) * (k - 1) + 1))),
      B.IsBIBD ((r - 1) * (k - 1) + 1) r 1)
    (hG : G.IsTree) (hG_edges : Fintype.card G.edgeSet = k) :
    n * (k - 1) / r ≤ linearExtremalNumber (expansionHypergraph G r (by omega)) n ∧
      n * (k - 1) ≤ r * linearExtremalNumber (expansionHypergraph G r (by omega)) n :=
  le_linearExtremalNumber_of_isLooseHypertree hr hk htn hS
    (isLooseHypertree_expansionHypergraph hG)
    ((card_edges_expansionHypergraph G r (by omega)).trans hG_edges)

/-- Real-valued lower bound on the linear Turán number of the `r`-uniform expansion of any
`k`-edge simple tree `G`: for `3 ≤ r`, `2 ≤ k`, `(r - 1) * (k - 1) + 1 ∣ n`, and any Steiner
system $S(2, r, (r - 1)(k - 1) + 1)$, `(n : ℝ) * ((k : ℝ) - 1) / r` is at most
`(linearExtremalNumber (expansionHypergraph G r (by omega)) n : ℝ)`. -/
theorem le_linearExtremalNumber_real_expansionHypergraph_of_isTree {r k n : ℕ} {U : Type*}
    [Fintype U] [DecidableEq U] {G : SimpleGraph U} [DecidableRel G.Adj]
    (hr : 3 ≤ r) (hk : 2 ≤ k) (htn : (r - 1) * (k - 1) + 1 ∣ n)
    (hS : ∃ B : Finset (Finset (Fin ((r - 1) * (k - 1) + 1))),
      B.IsBIBD ((r - 1) * (k - 1) + 1) r 1)
    (hG : G.IsTree) (hG_edges : Fintype.card G.edgeSet = k) :
    (n : ℝ) * ((k : ℝ) - 1) / r ≤
      (linearExtremalNumber (expansionHypergraph G r (by omega)) n : ℝ) :=
  le_linearExtremalNumber_real_of_isLooseHypertree hr hk htn hS
    (isLooseHypertree_expansionHypergraph hG)
    ((card_edges_expansionHypergraph G r (by omega)).trans hG_edges)

/-- Natural-number sharpness of the Steiner hypertree lower bound for linear stars: for `3 ≤ r`,
`2 ≤ k`, `(r - 1) * (k - 1) + 1 ∣ n`, and any Steiner system $S(2, r, (r - 1)(k - 1) + 1)$,
`linearExtremalNumber (starHypergraph k r (by omega)) n = n * (k - 1) / r` and
`r * linearExtremalNumber (starHypergraph k r (by omega)) n = n * (k - 1)`. -/
theorem linearExtremalNumber_starHypergraph_eq_of_isBIBD {r k n : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k)
    (htn : (r - 1) * (k - 1) + 1 ∣ n)
    (hS : ∃ B : Finset (Finset (Fin ((r - 1) * (k - 1) + 1))),
      B.IsBIBD ((r - 1) * (k - 1) + 1) r 1) :
    linearExtremalNumber (starHypergraph k r (by omega)) n = n * (k - 1) / r ∧
      r * linearExtremalNumber (starHypergraph k r (by omega)) n = n * (k - 1) := by
  have hlow := le_linearExtremalNumber_of_isLooseHypertree hr hk htn hS
    (isLooseHypertree_starHypergraph k r (by omega)) (card_edges_starHypergraph k r (by omega))
  have hup := linearExtremalNumber_starHypergraph_le (by omega : 2 ≤ r) (by omega : 1 ≤ k) n
  exact ⟨le_antisymm hup.2 hlow.1, le_antisymm hup.1 hlow.2⟩

/-- Real-valued sharpness of the Steiner hypertree lower bound for linear stars: for `3 ≤ r`,
`2 ≤ k`, `(r - 1) * (k - 1) + 1 ∣ n`, and any Steiner system $S(2, r, (r - 1)(k - 1) + 1)$,
`(linearExtremalNumber (starHypergraph k r (by omega)) n : ℝ) = (n : ℝ) * ((k : ℝ) - 1) / r`. -/
theorem linearExtremalNumber_starHypergraph_real_eq_of_isBIBD {r k n : ℕ} (hr : 3 ≤ r)
    (hk : 2 ≤ k) (htn : (r - 1) * (k - 1) + 1 ∣ n)
    (hS : ∃ B : Finset (Finset (Fin ((r - 1) * (k - 1) + 1))),
      B.IsBIBD ((r - 1) * (k - 1) + 1) r 1) :
    (linearExtremalNumber (starHypergraph k r (by omega)) n : ℝ) =
      (n : ℝ) * ((k : ℝ) - 1) / r := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  rw [eq_div_iff hrpos.ne']
  have hnat : r * linearExtremalNumber (starHypergraph k r (by omega)) n = n * (k - 1) :=
    (linearExtremalNumber_starHypergraph_eq_of_isBIBD hr hk htn hS).2
  have hreal : (linearExtremalNumber (starHypergraph k r (by omega)) n : ℝ) * (r : ℝ) =
      (n : ℝ) * ((k - 1 : ℕ) : ℝ) := by
    rw [mul_comm (linearExtremalNumber (starHypergraph k r (by omega)) n : ℝ) (r : ℝ)]
    exact_mod_cast hnat
  rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hreal

/-- Concrete non-vacuity witness at `r = 3`, `k = 4`, and `t = 7` constructed from the Fano plane
$S(2, 3, 7)$: for every `q : ℕ`,
`linearExtremalNumber (starHypergraph 4 3 (by decide)) (7 * q) = 7 * q` and
`7 * q ≤ linearExtremalNumber (bFourHypergraph 3 (by decide)) (7 * q)`. -/
theorem linearExtremalNumber_starHypergraph_four_seven_mul_witness (q : ℕ) :
    linearExtremalNumber (starHypergraph 4 3 (by decide)) (7 * q) = 7 * q ∧
      7 * q ≤ linearExtremalNumber (bFourHypergraph 3 (by decide)) (7 * q) := by
  have hS : ∃ B : Finset (Finset (Fin ((3 - 1) * (4 - 1) + 1))),
      B.IsBIBD ((3 - 1) * (4 - 1) + 1) 3 1 :=
    ⟨fanoBIBDHypergraph.edges, isBIBD_edges_fanoBIBDHypergraph⟩
  have hdvd : (3 - 1) * (4 - 1) + 1 ∣ 7 * q := ⟨q, by ring⟩
  have hstar := (linearExtremalNumber_starHypergraph_eq_of_isBIBD
    (r := 3) (k := 4) (n := 7 * q) (by decide) (by decide) hdvd hS).1
  have hb4 := (le_linearExtremalNumber_of_isLooseHypertree
    (r := 3) (k := 4) (n := 7 * q) (by decide) (by decide) hdvd hS
    (isLooseHypertree_bFourHypergraph 3 (by decide)) (card_edges_bFourHypergraph 3 (by decide))).1
  have hcalc : 7 * q * (4 - 1) / 3 = 7 * q := by
    rw [show 4 - 1 = 3 by rfl, mul_comm (7 * q) 3, Nat.mul_div_right _ (by decide)]
  exact ⟨hstar.trans hcalc, le_trans (le_of_eq hcalc.symm) hb4⟩

end LooseTreeAndLowerBound

end Papers.arxiv_2601_17325
