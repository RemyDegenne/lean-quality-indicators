module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Verónica Becher, Olivier Carton, and Santiago Figueira, "Rauzy complexity and block entropy",
arXiv:2406.18383 (v1), https://arxiv.org/abs/2406.18383v1. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2406_18383.MarkovGeneric

/-!
# Separation of Forward and Backward Rauzy Complexities

Proof of `Proposition~\ref{prop:gamma-beta}`, `Lemma~\ref{lem:snake}`, and
`Lemma~\ref{lem:freqs2betagamma}`:
- Order-`(\ell + 1)` snake Markov chains `snakeMarkovChain` on positive-weight labeled transition
  paths of length `\ell`, and the snake lower bound
  `\gamma(x) \ge \sum_{i \in Q} \pi_i \min(\theta_{i,0}, \theta_{i,1})` (`Lemma~\ref{lem:snake}`).
- Asymptotic word-frequency characterization of `\beta_\ell` and `\gamma_\ell`
  (`Lemma~\ref{lem:freqs2betagamma}`).
- Concrete 4-state Markov chain (`Figure~\ref{fig:Markovchain}`) whose generic sequence satisfies
  `\underline{\beta}(x) = \overline{\beta}(x) \le 9503 / 20736 < 11 / 24 \le
  \underline{\gamma}(x) = \overline{\gamma}(x)`, proving `\underline{\beta} \ne
  \underline{\gamma}` and `\overline{\beta} \ne \overline{\gamma}`
  (`Proposition~\ref{prop:gamma-beta}`).

## Main declarations
- `SnakeState`, `snakeMarkovChain`, `lem_snake`:
  snake Markov chain construction and `Lemma~\ref{lem:snake}`.
- `lem_freqs2betagamma`:
  `Lemma~\ref{lem:freqs2betagamma}` for limit frequencies of `(\ell + 1)`-blocks.
- `example4Chain`, `prop_gamma_beta_witness`, `prop_gamma_beta`:
  the 4-state Markov chain of `Figure~\ref{fig:Markovchain}` and separation of forward and backward
  Rauzy complexity functions (`Proposition~\ref{prop:gamma-beta}`).

## Source correspondence
In `rauzydim_R2.tex` (`arXiv:2406.18383v1`), Sections 1 and 5:
- `Proposition~\ref{prop:gamma-beta}` (Section 1, lines 365–368; Section 5, lines 1217–1252):
  `prop_gamma_beta_witness`, `prop_gamma_beta`.
- `Lemma~\ref{lem:snake}` (Section 5, lines 1115–1164):
  `SnakeState`, `snakeMarkovChain`, `lem_snake`.
- `Lemma~\ref{lem:freqs2betagamma}` (Section 5, lines 1168–1190): `lem_freqs2betagamma`.
- `Figure~\ref{fig:Markovchain}` (Section 5, lines 1194–1243): `example4Chain`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Topology
open Filter

namespace Papers.arxiv_2406_18383

/-! ### 1. Snake Markov Chains and Lemma~\ref{lem:snake} -/

section Snake

/-- A state of the order-`ℓ + 1` snake Markov chain of `M`: a path of `ℓ` consecutive
positive-weight transitions carrying `ℓ + 1` states and `ℓ` binary labels. -/
@[ext]
structure SnakeState {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) (ℓ : ℕ) where
  /-- Sequence of `ℓ + 1` states along the path. -/
  states : Fin (ℓ + 1) → Q
  /-- Sequence of `ℓ` transition labels along the path. -/
  word : Fin ℓ → Bool
  /-- Every transition step along the path has nonzero probability. -/
  trans_ne_zero : ∀ j : Fin ℓ, M.trans (states j.castSucc) (word j) (states j.succ) ≠ 0

instance instFintypeSnakeState {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) (ℓ : ℕ) :
    Fintype (SnakeState M ℓ) :=
  @Fintype.ofFinite _
    (Finite.of_injective (fun s : SnakeState M ℓ ↦ (s.states, s.word)) fun s₁ s₂ h ↦ by
      cases s₁; cases s₂
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl)

/-- Unnormalized stationary path weight `π(q_0) ∏_{j < ℓ} P^{(w_j)}(q_j, q_{j+1})`. -/
def snakeStatWeight {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) {ℓ : ℕ}
    (q : Fin (ℓ + 1) → Q) (w : Fin ℓ → Bool) : ℝ :=
  M.stat (q 0) * ∏ j : Fin ℓ, M.trans (q j.castSucc) (w j) (q j.succ)

lemma snakeStatWeight_nonneg {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) {ℓ : ℕ}
    (q : Fin (ℓ + 1) → Q) (w : Fin ℓ → Bool) :
    0 ≤ snakeStatWeight M q w :=
  mul_nonneg (M.stat_nonneg _) (Finset.prod_nonneg fun _ _ ↦ M.trans_nonneg _ _ _)

lemma snakeStatWeight_eq_zero_of_exists {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q)
    {ℓ : ℕ} {q : Fin (ℓ + 1) → Q} {w : Fin ℓ → Bool}
    (h : ¬ ∀ j : Fin ℓ, M.trans (q j.castSucc) (w j) (q j.succ) ≠ 0) :
    snakeStatWeight M q w = 0 := by
  push Not at h
  obtain ⟨j, hj⟩ := h
  rw [snakeStatWeight, Finset.prod_eq_zero (Finset.mem_univ j) hj, mul_zero]

lemma sum_snakeState_eq_sum {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) (ℓ : ℕ)
    (f : (Fin (ℓ + 1) → Q) → (Fin ℓ → Bool) → ℝ) :
    ∑ s : SnakeState M ℓ, snakeStatWeight M s.states s.word * f s.states s.word =
      ∑ q : Fin (ℓ + 1) → Q, ∑ w : Fin ℓ → Bool, snakeStatWeight M q w * f q w := by
  classical
  rw [← Fintype.sum_prod_type']
  let P : (Fin (ℓ + 1) → Q) × (Fin ℓ → Bool) → Prop :=
    fun p ↦ ∀ j : Fin ℓ, M.trans (p.1 j.castSucc) (p.2 j) (p.1 j.succ) ≠ 0
  let e : SnakeState M ℓ ≃ { p : (Fin (ℓ + 1) → Q) × (Fin ℓ → Bool) // P p } :=
    { toFun := fun s ↦ ⟨(s.states, s.word), s.trans_ne_zero⟩
      invFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have he : (∑ s : SnakeState M ℓ, snakeStatWeight M s.states s.word * f s.states s.word) =
      ∑ p : { p : (Fin (ℓ + 1) → Q) × (Fin ℓ → Bool) // P p },
        snakeStatWeight M p.1.1 p.1.2 * f p.1.1 p.1.2 :=
    Equiv.sum_comp e (fun p ↦ snakeStatWeight M p.1.1 p.1.2 * f p.1.1 p.1.2)
  rw [he]
  have hsub : (∑ p : { p : (Fin (ℓ + 1) → Q) × (Fin ℓ → Bool) // P p },
        snakeStatWeight M p.1.1 p.1.2 * f p.1.1 p.1.2) =
      ∑ p ∈ Finset.univ.filter P, snakeStatWeight M p.1 p.2 * f p.1 p.2 := by
    refine Finset.sum_bij (fun p _ ↦ p.1) (fun p _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, p.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.1 hp).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : P p
  · rw [ite_eq_left hp]
  · rw [ite_eq_right hp, snakeStatWeight_eq_zero_of_exists M hp, zero_mul]

/-- Transition probability kernel of the order-`ℓ + 1` snake Markov chain. -/
def snakeTrans {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) :
    (ℓ : ℕ) → SnakeState M ℓ → Bool → SnakeState M ℓ → ℝ
  | 0, s, b, s' => M.trans (s.states 0) b (s'.states 0)
  | m + 1, s, b, s' =>
      @ite ℝ ((∀ j : Fin (m + 1), s'.states j.castSucc = s.states j.succ) ∧
          (∀ j : Fin m, s'.word j.castSucc = s.word j.succ) ∧
          s'.word (Fin.last m) = b)
        (Classical.propDecidable _)
        (M.trans (s.states (Fin.last (m + 1))) b (s'.states (Fin.last (m + 1)))) 0

lemma snakeTrans_nonneg {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) (ℓ : ℕ)
    (s : SnakeState M ℓ) (b : Bool) (s' : SnakeState M ℓ) :
    0 ≤ snakeTrans M ℓ s b s' := by
  cases ℓ with
  | zero => exact M.trans_nonneg _ _ _
  | succ m =>
    dsimp only [snakeTrans]
    split_ifs
    · exact M.trans_nonneg _ _ _
    · exact le_rfl

/-- Extend a snake state of length `m + 1` forward by one nonzero transition emitting `b` into
state `q'`. -/
def extendSnake {Q : Type*} [Fintype Q] {M : LabeledMarkovChain Q} {m : ℕ}
    (s : SnakeState M (m + 1)) (b : Bool) (q' : Q)
    (hq' : M.trans (s.states (Fin.last (m + 1))) b q' ≠ 0) : SnakeState M (m + 1) where
  states := Fin.snoc (fun j : Fin (m + 1) ↦ s.states j.succ) q'
  word := Fin.snoc (fun j : Fin m ↦ s.word j.succ) b
  trans_ne_zero j := by
    refine Fin.lastCases ?_ ?_ j
    · have h2 : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
      simp only [Fin.snoc_castSucc, h2, Fin.snoc_last]
      exact hq'
    · intro r
      have hsucc : r.castSucc.succ = r.succ.castSucc := rfl
      simp only [Fin.snoc_castSucc, hsucc]
      exact s.trans_ne_zero r.succ

lemma sum_snakeTrans_eq_transOut {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) (ℓ : ℕ)
    (s : SnakeState M ℓ) (b : Bool) :
    ∑ s' : SnakeState M ℓ, snakeTrans M ℓ s b s' = M.transOut (s.states (Fin.last ℓ)) b := by
  classical
  cases ℓ with
  | zero =>
    let e : SnakeState M 0 ≃ Q :=
      { toFun := fun t ↦ t.states 0
        invFun := fun q ↦ ⟨fun _ ↦ q, Fin.elim0, fun j ↦ j.elim0⟩
        left_inv := fun t ↦ by
          ext i
          · exact congrArg t.states (Fin.ext (by omega))
          · exact i.elim0
        right_inv := fun _ ↦ rfl }
    rw [← e.symm.sum_comp]
    simp only [snakeTrans, Fin.last_zero, LabeledMarkovChain.transOut_def, e, Equiv.coe_fn_symm_mk]
  | succ m =>
    have hmatch : ∀ s' : SnakeState M (m + 1),
        (∀ j : Fin (m + 1), s'.states j.castSucc = s.states j.succ) ∧
        (∀ j : Fin m, s'.word j.castSucc = s.word j.succ) ∧
        s'.word (Fin.last m) = b ↔
          ∃ hq' : M.trans (s.states (Fin.last (m + 1))) b (s'.states (Fin.last (m + 1))) ≠ 0,
            s' = extendSnake s b (s'.states (Fin.last (m + 1))) hq' := by
      intro s'
      constructor
      · rintro ⟨hs, hw, hlast⟩
        have hq' : M.trans (s.states (Fin.last (m + 1))) b
            (s'.states (Fin.last (m + 1))) ≠ 0 := by
          have hz := s'.trans_ne_zero (Fin.last m)
          have h1 : (Fin.last m).castSucc = Fin.castSucc (Fin.last m) := rfl
          have h2 : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
          rw [h1, hs (Fin.last m), h2, hlast] at hz
          exact hz
        refine ⟨hq', ?_⟩
        ext i
        · refine Fin.lastCases ?_ ?_ i
          · simp [extendSnake]
          · intro j; simp [extendSnake, hs j]
        · refine Fin.lastCases ?_ ?_ i
          · simp [extendSnake, hlast]
          · intro j; simp [extendSnake, hw j]
      · rintro ⟨hq', hs'_eq⟩
        rw [hs'_eq]
        refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_⟩
        · simp [extendSnake]
        · simp [extendSnake]
        · simp [extendSnake]
    have hqsum : ∑ q' : Q, M.trans (s.states (Fin.last (m + 1))) b q' =
        ∑ q' ∈ Finset.univ.filter (fun q' : Q ↦
          M.trans (s.states (Fin.last (m + 1))) b q' ≠ 0),
          M.trans (s.states (Fin.last (m + 1))) b q' := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q' _ ↦ ?_
      by_cases hq' : M.trans (s.states (Fin.last (m + 1))) b q' = 0
      · simp [hq']
      · simp [hq']
    rw [LabeledMarkovChain.transOut_def, hqsum]
    have hfilter : ∑ s' : SnakeState M (m + 1), snakeTrans M (m + 1) s b s' =
        ∑ s' ∈ Finset.univ.filter (fun s' : SnakeState M (m + 1) ↦
          (∀ j : Fin (m + 1), s'.states j.castSucc = s.states j.succ) ∧
          (∀ j : Fin m, s'.word j.castSucc = s.word j.succ) ∧
          s'.word (Fin.last m) = b),
          M.trans (s.states (Fin.last (m + 1))) b (s'.states (Fin.last (m + 1))) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      dsimp only [snakeTrans]
      split_ifs with h
      · rfl
      · rfl
    rw [hfilter]
    refine Finset.sum_bij (fun s' _ ↦ s'.states (Fin.last (m + 1))) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro s' hs'
      have hs'' := (Finset.mem_filter.1 hs').2
      obtain ⟨hq', _⟩ := (hmatch s').1 hs''
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hq'⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      obtain ⟨hq1, hs1⟩ := (hmatch s₁).1 (Finset.mem_filter.1 hs₁).2
      obtain ⟨hq2, hs2⟩ := (hmatch s₂).1 (Finset.mem_filter.1 hs₂).2
      rw [hs1, hs2]
      congr 1
    · intro q' hq'
      have hne : M.trans (s.states (Fin.last (m + 1))) b q' ≠ 0 := (Finset.mem_filter.1 hq').2
      have hlast : (extendSnake s b q' hne).states (Fin.last (m + 1)) = q' := by
        simp [extendSnake]
      refine ⟨extendSnake s b q' hne, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hlast⟩
      refine (hmatch _).2 ⟨?_, ?_⟩
      · rw [hlast]
        exact hne
      · simp [hlast]

/-- Prepend a nonzero initial transition from `q₀` emitting `b₀` before a snake state `s'`. -/
def prependSnake {Q : Type*} [Fintype Q] {M : LabeledMarkovChain Q} {m : ℕ}
    (q₀ : Q) (b₀ : Bool) (s' : SnakeState M (m + 1))
    (hq₀ : M.trans q₀ b₀ (s'.states 0) ≠ 0) : SnakeState M (m + 1) where
  states := Fin.cons q₀ (fun j : Fin (m + 1) ↦ s'.states j.castSucc)
  word := Fin.cons b₀ (fun j : Fin m ↦ s'.word j.castSucc)
  trans_ne_zero j := by
    refine Fin.cases ?_ ?_ j
    · have h1 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := Fin.ext rfl
      have h2 : (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)) := Fin.ext rfl
      simp only [h1, Fin.cons_zero, h2, Fin.cons_one]
      exact hq₀
    · intro r
      have h1 : (r.succ).castSucc = (r.castSucc).succ := rfl
      simp only [h1, Fin.cons_succ]
      exact s'.trans_ne_zero r.castSucc

lemma snake_stat_stationary {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) (ℓ : ℕ)
    (s' : SnakeState M ℓ) :
    ∑ s : SnakeState M ℓ, ∑ b : Bool, snakeStatWeight M s.states s.word * snakeTrans M ℓ s b s' =
      snakeStatWeight M s'.states s'.word := by
  classical
  cases ℓ with
  | zero =>
    let e : SnakeState M 0 ≃ Q :=
      { toFun := fun t ↦ t.states 0
        invFun := fun q ↦ ⟨fun _ ↦ q, Fin.elim0, fun j ↦ j.elim0⟩
        left_inv := fun t ↦ by
          ext i
          · exact congrArg t.states (Fin.ext (by omega))
          · exact i.elim0
        right_inv := fun _ ↦ rfl }
    rw [← e.symm.sum_comp]
    simp only [snakeStatWeight, Finset.univ_eq_empty, Finset.prod_empty, mul_one, snakeTrans, e,
      Equiv.coe_fn_symm_mk]
    exact M.stat_stationary (s'.states 0)
  | succ m =>
    have hcond : ∀ (s : SnakeState M (m + 1)) (b : Bool),
        ((∀ j : Fin (m + 1), s'.states j.castSucc = s.states j.succ) ∧
          (∀ j : Fin m, s'.word j.castSucc = s.word j.succ) ∧
          s'.word (Fin.last m) = b) ↔
          (b = s'.word (Fin.last m) ∧
            ∃ hq₀ : M.trans (s.states 0) (s.word 0) (s'.states 0) ≠ 0,
              s = prependSnake (s.states 0) (s.word 0) s' hq₀) := by
      intro s b
      constructor
      · rintro ⟨hs, hw, hb⟩
        have hq₀ : M.trans (s.states 0) (s.word 0) (s'.states 0) ≠ 0 := by
          have hz : M.trans (s.states 0) (s.word 0) (s.states 1) ≠ 0 := s.trans_ne_zero 0
          have hs0 : s'.states 0 = s.states 1 := hs 0
          rw [← hs0] at hz
          exact hz
        refine ⟨hb.symm, hq₀, ?_⟩
        ext i
        · refine Fin.cases ?_ ?_ i
          · simp [prependSnake]
          · intro j; simp [prependSnake, (hs j).symm]
        · refine Fin.cases ?_ ?_ i
          · simp [prependSnake]
          · intro j; simp [prependSnake, (hw j).symm]
      · rintro ⟨rfl, hq₀, hs_eq⟩
        rw [hs_eq]
        refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_⟩
        · simp [prependSnake]
        · simp [prependSnake]
        · simp
    have hcollapse : ∀ s : SnakeState M (m + 1),
        (∑ b : Bool, snakeStatWeight M s.states s.word * snakeTrans M (m + 1) s b s') =
          if ∃ hq₀ : M.trans (s.states 0) (s.word 0) (s'.states 0) ≠ 0,
              s = prependSnake (s.states 0) (s.word 0) s' hq₀ then
            snakeStatWeight M s.states s.word *
              M.trans (s.states (Fin.last (m + 1))) (s'.word (Fin.last m))
                (s'.states (Fin.last (m + 1)))
          else 0 := by
      intro s
      rw [Finset.sum_eq_single (s'.word (Fin.last m))]
      · dsimp only [snakeTrans]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; exact h2 ((hcond s _).1 h1).2
        · exfalso; exact h1 ((hcond s _).2 ⟨rfl, h2⟩)
        · simp
      · intro b _ hne
        dsimp only [snakeTrans]
        split_ifs with h
        · exfalso; exact hne ((hcond s b).1 h).1
        · rw [mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    simp_rw [hcollapse]
    have hprod_split : ∀ (q₀ : Q) (b₀ : Bool)
        (hq₀ : M.trans q₀ b₀ (s'.states 0) ≠ 0),
        snakeStatWeight M (prependSnake q₀ b₀ s' hq₀).states
            (prependSnake q₀ b₀ s' hq₀).word *
          M.trans ((prependSnake q₀ b₀ s' hq₀).states (Fin.last (m + 1)))
            (s'.word (Fin.last m)) (s'.states (Fin.last (m + 1))) =
          M.stat q₀ * M.trans q₀ b₀ (s'.states 0) *
            ∏ j : Fin (m + 1), M.trans (s'.states j.castSucc) (s'.word j) (s'.states j.succ) := by
      intro q₀ b₀ hq₀
      rw [snakeStatWeight, Fin.prod_univ_succ]
      have h0 : (prependSnake q₀ b₀ s' hq₀).states 0 = q₀ := rfl
      have h1 : (prependSnake q₀ b₀ s' hq₀).states (1 : Fin (m + 2)) = s'.states 0 := rfl
      have hw0 : (prependSnake q₀ b₀ s' hq₀).word 0 = b₀ := rfl
      have hlast : (prependSnake q₀ b₀ s' hq₀).states (Fin.last (m + 1)) =
          s'.states (Fin.last m).castSucc := rfl
      have htail :
          (∏ i : Fin m,
            M.trans ((prependSnake q₀ b₀ s' hq₀).states i.succ.castSucc)
              ((prependSnake q₀ b₀ s' hq₀).word i.succ)
              ((prependSnake q₀ b₀ s' hq₀).states i.succ.succ)) *
            M.trans (s'.states (Fin.last m).castSucc) (s'.word (Fin.last m))
              (s'.states (Fin.last (m + 1))) =
          ∏ j : Fin (m + 1), M.trans (s'.states j.castSucc) (s'.word j) (s'.states j.succ) := by
        rw [Fin.prod_univ_castSucc, Fin.succ_last]
        congr 1
      have h0_cast : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := Fin.ext rfl
      have h0_succ : (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)) := Fin.ext rfl
      rw [h0_cast, h0_succ, h0, h1, hw0, hlast]
      calc (M.stat q₀ * (M.trans q₀ b₀ (s'.states 0) *
              ∏ i : Fin m, M.trans ((prependSnake q₀ b₀ s' hq₀).states i.succ.castSucc)
                ((prependSnake q₀ b₀ s' hq₀).word i.succ)
                ((prependSnake q₀ b₀ s' hq₀).states i.succ.succ))) *
            M.trans (s'.states (Fin.last m).castSucc) (s'.word (Fin.last m))
              (s'.states (Fin.last (m + 1)))
          = (M.stat q₀ * M.trans q₀ b₀ (s'.states 0)) *
              ((∏ i : Fin m, M.trans ((prependSnake q₀ b₀ s' hq₀).states i.succ.castSucc)
                ((prependSnake q₀ b₀ s' hq₀).word i.succ)
                ((prependSnake q₀ b₀ s' hq₀).states i.succ.succ)) *
                M.trans (s'.states (Fin.last m).castSucc) (s'.word (Fin.last m))
                  (s'.states (Fin.last (m + 1)))) := by ring
        _ = M.stat q₀ * M.trans q₀ b₀ (s'.states 0) *
              ∏ j : Fin (m + 1), M.trans (s'.states j.castSucc) (s'.word j) (s'.states j.succ) := by
            rw [htail]
    rw [← Finset.sum_filter
      (p := fun s : SnakeState M (m + 1) ↦
        ∃ hq₀ : M.trans (s.states 0) (s.word 0) (s'.states 0) ≠ 0,
          s = prependSnake (s.states 0) (s.word 0) s' hq₀)]
    have hbij : (∑ s ∈ Finset.univ.filter (fun s : SnakeState M (m + 1) ↦
          ∃ hq₀ : M.trans (s.states 0) (s.word 0) (s'.states 0) ≠ 0,
            s = prependSnake (s.states 0) (s.word 0) s' hq₀),
          snakeStatWeight M s.states s.word *
            M.trans (s.states (Fin.last (m + 1))) (s'.word (Fin.last m))
              (s'.states (Fin.last (m + 1)))) =
        ∑ p ∈ (Finset.univ : Finset (Q × Bool)).filter (fun p ↦
          M.trans p.1 p.2 (s'.states 0) ≠ 0),
          M.stat p.1 * M.trans p.1 p.2 (s'.states 0) *
            ∏ j : Fin (m + 1), M.trans (s'.states j.castSucc) (s'.word j) (s'.states j.succ) := by
      refine Finset.sum_bij (fun s _ ↦ (s.states 0, s.word 0)) ?_ ?_ ?_ ?_
      · intro s hs
        obtain ⟨hq₀, _⟩ := (Finset.mem_filter.1 hs).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hq₀⟩
      · intro s₁ hs₁ s₂ hs₂ heq
        obtain ⟨hq1, h1⟩ := (Finset.mem_filter.1 hs₁).2
        obtain ⟨hq2, h2⟩ := (Finset.mem_filter.1 hs₂).2
        have hq_eq : s₁.states 0 = s₂.states 0 := (Prod.mk.inj heq).1
        have hb_eq : s₁.word 0 = s₂.word 0 := (Prod.mk.inj heq).2
        rw [h1, h2]
        congr 1
      · intro p hp
        have hq₀ : M.trans p.1 p.2 (s'.states 0) ≠ 0 := (Finset.mem_filter.1 hp).2
        refine ⟨prependSnake p.1 p.2 s' hq₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq₀, rfl⟩,
          rfl⟩
      · intro s hs
        obtain ⟨hq₀, hs_eq⟩ := (Finset.mem_filter.1 hs).2
        conv_lhs => rw [hs_eq]
        exact hprod_split (s.states 0) (s.word 0) hq₀
    rw [hbij, Finset.sum_filter]
    have hpull : ∀ p : Q × Bool,
        (if M.trans p.1 p.2 (s'.states 0) ≠ 0 then
          M.stat p.1 * M.trans p.1 p.2 (s'.states 0) *
            ∏ j : Fin (m + 1), M.trans (s'.states j.castSucc) (s'.word j) (s'.states j.succ)
        else 0) =
        (if M.trans p.1 p.2 (s'.states 0) ≠ 0 then
          M.stat p.1 * M.trans p.1 p.2 (s'.states 0) else 0) *
          ∏ j : Fin (m + 1), M.trans (s'.states j.castSucc) (s'.word j) (s'.states j.succ) := by
      intro p
      split_ifs <;> ring
    simp_rw [hpull]
    have hfull : (∑ p : Q × Bool,
          (if M.trans p.1 p.2 (s'.states 0) ≠ 0 then
            M.stat p.1 * M.trans p.1 p.2 (s'.states 0) else 0) *
            ∏ j : Fin (m + 1), M.trans (s'.states j.castSucc) (s'.word j) (s'.states j.succ)) =
        (∑ q₀ : Q, ∑ b₀ : Bool, M.stat q₀ * M.trans q₀ b₀ (s'.states 0)) *
          ∏ j : Fin (m + 1), M.trans (s'.states j.castSucc) (s'.word j) (s'.states j.succ) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q₀ _ ↦ Finset.sum_congr rfl fun b₀ _ ↦ ?_
      by_cases hq₀ : M.trans q₀ b₀ (s'.states 0) = 0
      · simp [hq₀]
      · simp [hq₀]
    rw [hfull, M.stat_stationary (s'.states 0), snakeStatWeight]

/-- Order-`ℓ + 1` snake Markov chain of `M` (`Section 5` of the paper). -/
def snakeMarkovChain {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) (ℓ : ℕ) :
    LabeledMarkovChain (SnakeState M ℓ) where
  trans s b s' := snakeTrans M ℓ s b s'
  trans_nonneg s b s' := snakeTrans_nonneg M ℓ s b s'
  trans_sum_one s := by
    simp_rw [sum_snakeTrans_eq_transOut, Fintype.sum_bool, add_comm]
    exact M.transOut_sum_bool (s.states (Fin.last ℓ))
  stat s := snakeStatWeight M s.states s.word
  stat_nonneg s := snakeStatWeight_nonneg M s.states s.word
  stat_sum_one := by
    rw [← mul_one (∑ s : SnakeState M ℓ, snakeStatWeight M s.states s.word)]
    have h1 := sum_snakeState_eq_sum M ℓ (fun _ _ ↦ (1 : ℝ))
    simp_rw [mul_one] at h1
    rw [h1]
    clear h1
    induction ℓ with
    | zero =>
      let eq0 : (Fin 1 → Q) ≃ Q :=
        { toFun := fun q ↦ q 0
          invFun := fun r _ ↦ r
          left_inv := fun q ↦ by funext i; exact congrArg q (Fin.ext (by omega))
          right_inv := fun _ ↦ rfl }
      rw [← eq0.symm.sum_comp]
      simp only [snakeStatWeight, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
        Fintype.sum_unique, eq0, Equiv.coe_fn_symm_mk]
      exact M.stat_sum_one
    | succ m ih =>
      let eqS : (Fin (m + 2) → Q) ≃ (Fin (m + 1) → Q) × Q :=
        { toFun := fun q ↦ (fun j ↦ q j.castSucc, q (Fin.last (m + 1)))
          invFun := fun p ↦ Fin.snoc p.1 p.2
          left_inv := fun q ↦ by
            funext i
            refine Fin.lastCases ?_ ?_ i <;> simp
          right_inv := fun p ↦ by
            ext1
            · funext j; simp
            · simp }
      let ewS : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool :=
        { toFun := fun w ↦ (fun j ↦ w j.castSucc, w (Fin.last m))
          invFun := fun p ↦ Fin.snoc p.1 p.2
          left_inv := fun w ↦ by
            funext i
            refine Fin.lastCases ?_ ?_ i <;> simp
          right_inv := fun p ↦ by
            ext1
            · funext j; simp
            · simp }
      rw [← eqS.symm.sum_comp]
      have hswap : ∀ q₀ : Fin (m + 1) → Q, ∀ q' : Q,
          (∑ w : Fin (m + 1) → Bool, snakeStatWeight M (eqS.symm (q₀, q')) w) =
            ∑ w₀ : Fin m → Bool, ∑ b : Bool,
              snakeStatWeight M q₀ w₀ * M.trans (q₀ (Fin.last m)) b q' := by
        intro q₀ q'
        rw [← ewS.symm.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w₀ _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [snakeStatWeight, eqS, ewS, Equiv.coe_fn_symm_mk, Fin.prod_univ_castSucc]
        have h0 : (Fin.snoc q₀ q' : Fin (m + 2) → Q) 0 = q₀ 0 := by simp
        have hlast : (Fin.snoc q₀ q' : Fin (m + 2) → Q) (Fin.last m).castSucc =
            q₀ (Fin.last m) := by simp
        have hlast2 : (Fin.snoc q₀ q' : Fin (m + 2) → Q) (Fin.last m).succ = q' := by
          simp [Fin.succ_last]
        have hblast : (Fin.snoc w₀ b : Fin (m + 1) → Bool) (Fin.last m) = b := by simp
        rw [h0, hlast, hlast2, hblast]
        have hprod : ∏ i : Fin m, M.trans ((Fin.snoc q₀ q' : Fin (m + 2) → Q) i.castSucc.castSucc)
            ((Fin.snoc w₀ b : Fin (m + 1) → Bool) i.castSucc)
            ((Fin.snoc q₀ q' : Fin (m + 2) → Q) i.castSucc.succ) =
            ∏ i : Fin m, M.trans (q₀ i.castSucc) (w₀ i) (q₀ i.succ) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hsuc : i.castSucc.succ = i.succ.castSucc := rfl
          rw [hsuc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        rw [hprod]
        ring
      rw [Fintype.sum_prod_type]
      simp_rw [hswap]
      have hinner : ∀ q₀ : Fin (m + 1) → Q,
          (∑ q' : Q, ∑ w₀ : Fin m → Bool, ∑ b : Bool,
            snakeStatWeight M q₀ w₀ * M.trans (q₀ (Fin.last m)) b q') =
            ∑ w₀ : Fin m → Bool, snakeStatWeight M q₀ w₀ := by
        intro q₀
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w₀ _ ↦ ?_
        rw [Finset.sum_comm]
        have hsum_b : ∑ b : Bool, ∑ q' : Q,
            snakeStatWeight M q₀ w₀ * M.trans (q₀ (Fin.last m)) b q' =
            snakeStatWeight M q₀ w₀ *
              ∑ b : Bool, ∑ q' : Q, M.trans (q₀ (Fin.last m)) b q' := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum]
        rw [hsum_b, M.trans_sum_one, mul_one]
      simp_rw [hinner]
      exact ih
  stat_stationary s' := snake_stat_stationary M ℓ s'

@[simp] lemma snakeMarkovChain_stat {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q)
    (ℓ : ℕ) (s : SnakeState M ℓ) :
    (snakeMarkovChain M ℓ).stat s = snakeStatWeight M s.states s.word := rfl

@[simp] lemma snakeMarkovChain_transOut {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q)
    (ℓ : ℕ) (s : SnakeState M ℓ) (b : Bool) :
    (snakeMarkovChain M ℓ).transOut s b = M.transOut (s.states (Fin.last ℓ)) b :=
  sum_snakeTrans_eq_transOut M ℓ s b

lemma sum_snakeStatWeight_last_eq_pathWeight {Q : Type*} [Fintype Q]
    (M : LabeledMarkovChain Q) (ℓ : ℕ) (w : Fin ℓ → Bool) (r : Q) :
    (∑ q : Fin (ℓ + 1) → Q,
      @ite ℝ (q (Fin.last ℓ) = r) (Classical.propDecidable _) (snakeStatWeight M q w) 0) =
      ∑ q₀ : Q, M.stat q₀ * pathWeight M q₀ (blockToWord w) r := by
  classical
  induction ℓ generalizing r with
  | zero =>
    let eq0 : (Fin 1 → Q) ≃ Q :=
      { toFun := fun q ↦ q 0
        invFun := fun r' _ ↦ r'
        left_inv := fun q ↦ by funext i; exact congrArg q (Fin.ext (by omega))
        right_inv := fun _ ↦ rfl }
    rw [← eq0.symm.sum_comp]
    have hnil : blockToWord w = [] := by simp [blockToWord_def]
    rw [hnil]
    refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
    have hstat : snakeStatWeight M (eq0.symm q₀) w = M.stat q₀ := by
      simp [snakeStatWeight, eq0]
    have hlast : eq0.symm q₀ (Fin.last 0) = q₀ := rfl
    rw [hstat, hlast, pathWeight_nil]
    by_cases hqr : q₀ = r <;> simp [hqr]
  | succ m ih =>
    let eqS : (Fin (m + 2) → Q) ≃ (Fin (m + 1) → Q) × Q :=
      { toFun := fun q ↦ (fun j ↦ q j.castSucc, q (Fin.last (m + 1)))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun q ↦ by
          funext i
          refine Fin.lastCases ?_ ?_ i <;> simp
        right_inv := fun p ↦ by
          ext1
          · funext j; simp
          · simp }
    let w₀ : Fin m → Bool := fun j ↦ w j.castSucc
    have hsnoc : blockToWord w = blockToWord w₀ ++ [w (Fin.last m)] := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      have hilt : i < m + 1 := by simpa using hi1
      simp only [blockToWord_def, List.getElem_ofFn]
      by_cases him : i < m
      · rw [List.getElem_append_left (by simp [him])]
        simp [w₀, Fin.castSucc]
      · have hieq : i = m := by omega
        subst hieq
        rw [List.getElem_append_right (by simp)]
        simp [Fin.last]
    rw [← eqS.symm.sum_comp, Fintype.sum_prod_type]
    have hcollapse : ∀ q₀ : Fin (m + 1) → Q,
        (∑ q' : Q,
          @ite ℝ (eqS.symm (q₀, q') (Fin.last (m + 1)) = r) (Classical.propDecidable _)
            (snakeStatWeight M (eqS.symm (q₀, q')) w) 0) =
          snakeStatWeight M q₀ w₀ * M.trans (q₀ (Fin.last m)) (w (Fin.last m)) r := by
      intro q₀
      rw [Finset.sum_eq_single r]
      · have hlast : eqS.symm (q₀, r) (Fin.last (m + 1)) = r := by simp [eqS]
        rw [ite_eq_left hlast]
        simp only [snakeStatWeight, eqS, Equiv.coe_fn_symm_mk, Fin.prod_univ_castSucc]
        have h0 : (Fin.snoc q₀ r : Fin (m + 2) → Q) 0 = q₀ 0 := rfl
        have hl1 : (Fin.snoc q₀ r : Fin (m + 2) → Q) (Fin.last m).castSucc =
            q₀ (Fin.last m) := by simp
        have hl2 : (Fin.snoc q₀ r : Fin (m + 2) → Q) (Fin.last m).succ = r := by
          simp [Fin.succ_last]
        have hprod : ∏ i : Fin m, M.trans ((Fin.snoc q₀ r : Fin (m + 2) → Q) i.castSucc.castSucc)
            (w i.castSucc) ((Fin.snoc q₀ r : Fin (m + 2) → Q) i.castSucc.succ) =
            ∏ i : Fin m, M.trans (q₀ i.castSucc) (w₀ i) (q₀ i.succ) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hsuc : i.castSucc.succ = i.succ.castSucc := rfl
          rw [hsuc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        rw [h0, hl1, hl2, hprod]
        ring
      · intro q' _ hne
        have hne' : eqS.symm (q₀, q') (Fin.last (m + 1)) ≠ r := by simpa [eqS] using hne
        exact ite_eq_right hne'
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    simp_rw [hcollapse]
    have hsplit : (∑ q₀ : Fin (m + 1) → Q,
          snakeStatWeight M q₀ w₀ * M.trans (q₀ (Fin.last m)) (w (Fin.last m)) r) =
        ∑ s : Q, (∑ q₀ : Fin (m + 1) → Q,
          @ite ℝ (q₀ (Fin.last m) = s) (Classical.propDecidable _)
            (snakeStatWeight M q₀ w₀) 0) *
            M.trans s (w (Fin.last m)) r := by
      have hite : ∀ q₀ : Fin (m + 1) → Q,
          snakeStatWeight M q₀ w₀ * M.trans (q₀ (Fin.last m)) (w (Fin.last m)) r =
          ∑ s : Q, (@ite ℝ (q₀ (Fin.last m) = s) (Classical.propDecidable _)
            (snakeStatWeight M q₀ w₀) 0) *
            M.trans s (w (Fin.last m)) r := by
        intro q₀
        rw [Finset.sum_eq_single (q₀ (Fin.last m))]
        · simp
        · intro s _ hne
          rw [ite_eq_right hne.symm, zero_mul]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      simp_rw [hite]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_mul]
    rw [hsplit]
    have hih_sum : (∑ s : Q, (∑ q₀ : Fin (m + 1) → Q,
          @ite ℝ (q₀ (Fin.last m) = s) (Classical.propDecidable _)
            (snakeStatWeight M q₀ w₀) 0) *
            M.trans s (w (Fin.last m)) r) =
        ∑ s : Q, (∑ q₀ : Q, M.stat q₀ * pathWeight M q₀ (blockToWord w₀) s) *
          M.trans s (w (Fin.last m)) r := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [ih w₀ s]
    rw [hih_sum, hsnoc]
    simp_rw [pathWeight_append, pathWeight_singleton, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring

lemma cylProb_blockToWord_append_eq_sum_snake {Q : Type*} [Fintype Q]
    (M : LabeledMarkovChain Q) (ℓ : ℕ) (w : Fin ℓ → Bool) (b : Bool) :
    cylProb M (blockToWord w ++ [b]) =
      ∑ s : SnakeState M ℓ,
        if s.word = w then (snakeMarkovChain M ℓ).stat s * (snakeMarkovChain M ℓ).transOut s b
        else 0 := by
  classical
  have h1 : (∑ s : SnakeState M ℓ,
        if s.word = w then (snakeMarkovChain M ℓ).stat s * (snakeMarkovChain M ℓ).transOut s b
        else 0) =
      ∑ s : SnakeState M ℓ,
        snakeStatWeight M s.states s.word *
          (if s.word = w then M.transOut (s.states (Fin.last ℓ)) b else 0) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hw : s.word = w <;> simp [hw]
  rw [h1, sum_snakeState_eq_sum M ℓ
    (fun q w' ↦ if w' = w then M.transOut (q (Fin.last ℓ)) b else 0)]
  have hcollapse : ∀ q : Fin (ℓ + 1) → Q,
      (∑ w' : Fin ℓ → Bool,
        snakeStatWeight M q w' * (if w' = w then M.transOut (q (Fin.last ℓ)) b else 0)) =
      snakeStatWeight M q w * M.transOut (q (Fin.last ℓ)) b := by
    intro q
    rw [Finset.sum_eq_single w]
    · simp
    · intro w' _ hne
      rw [ite_eq_right hne, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  simp_rw [hcollapse]
  have hsplit : (∑ q : Fin (ℓ + 1) → Q,
        snakeStatWeight M q w * M.transOut (q (Fin.last ℓ)) b) =
      ∑ r : Q, (∑ q : Fin (ℓ + 1) → Q,
        @ite ℝ (q (Fin.last ℓ) = r) (Classical.propDecidable _)
          (snakeStatWeight M q w) 0) * M.transOut r b := by
    have hite : ∀ q : Fin (ℓ + 1) → Q,
        snakeStatWeight M q w * M.transOut (q (Fin.last ℓ)) b =
        ∑ r : Q, (@ite ℝ (q (Fin.last ℓ) = r) (Classical.propDecidable _)
          (snakeStatWeight M q w) 0) *
          M.transOut r b := by
      intro q
      rw [Finset.sum_eq_single (q (Fin.last ℓ))]
      · simp
      · intro r _ hne
        rw [ite_eq_right hne.symm, zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    simp_rw [hite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_mul]
  rw [hsplit]
  simp_rw [sum_snakeStatWeight_last_eq_pathWeight, LabeledMarkovChain.transOut_def]
  rw [cylProb_def]
  simp_rw [pathWeight_append, pathWeight_singleton]
  symm
  calc ∑ r : Q, (∑ q₀ : Q, M.stat q₀ * pathWeight M q₀ (blockToWord w) r) * ∑ q' : Q, M.trans r b q'
      = ∑ r : Q, ∑ q₀ : Q, ∑ q' : Q,
          M.stat q₀ * (pathWeight M q₀ (blockToWord w) r * M.trans r b q') := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q' _ ↦ ?_
        ring
    _ = ∑ q₀ : Q, ∑ q' : Q, M.stat q₀ *
          ∑ r : Q, pathWeight M q₀ (blockToWord w) r * M.trans r b q' := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q' _ ↦ ?_
        rw [Finset.mul_sum]

lemma sum_snakeStat_last_eq_stat {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q)
    (ℓ : ℕ) (r : Q) :
    (∑ s : SnakeState M ℓ,
      @ite ℝ (s.states (Fin.last ℓ) = r) (Classical.propDecidable _)
        ((snakeMarkovChain M ℓ).stat s) 0) =
      M.stat r := by
  classical
  have h1 : (∑ s : SnakeState M ℓ,
        @ite ℝ (s.states (Fin.last ℓ) = r) (Classical.propDecidable _)
          ((snakeMarkovChain M ℓ).stat s) 0) =
      ∑ s : SnakeState M ℓ,
        snakeStatWeight M s.states s.word *
          (@ite ℝ (s.states (Fin.last ℓ) = r) (Classical.propDecidable _) 1 0) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> simp
  rw [h1, sum_snakeState_eq_sum M ℓ
    (fun q _ ↦ @ite ℝ (q (Fin.last ℓ) = r) (Classical.propDecidable _) 1 0)]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp_rw [sum_snakeStatWeight_last_eq_pathWeight]
  rw [Finset.sum_comm]
  have hstat_step : ∀ k : ℕ, ∀ q' : Q,
      (∑ q₀ : Q, M.stat q₀ * ∑ w : Fin k → Bool, pathWeight M q₀ (blockToWord w) q') =
        M.stat q' := by
    intro k
    induction k with
    | zero =>
      intro q'
      have huniq : Unique (Fin 0 → Bool) := inferInstance
      rw [Finset.univ_unique (α := Fin 0 → Bool)]
      simp_rw [Finset.sum_singleton]
      have hnil : ∀ w : Fin 0 → Bool, blockToWord w = [] := fun w ↦ by simp [blockToWord_def]
      simp_rw [hnil, pathWeight_nil]
      rw [Finset.sum_eq_single q']
      · simp
      · intro q₀ _ hne
        simp [hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    | succ m ih =>
      intro q'
      let e : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool :=
        { toFun := fun w ↦ (fun j ↦ w j.castSucc, w (Fin.last m))
          invFun := fun p ↦ Fin.snoc p.1 p.2
          left_inv := fun w ↦ by
            funext i
            refine Fin.lastCases ?_ ?_ i <;> simp
          right_inv := fun p ↦ by
            ext1
            · funext j; simp
            · simp }
      have hsplit_w : ∀ q₀ : Q,
          (∑ w : Fin (m + 1) → Bool, pathWeight M q₀ (blockToWord w) q') =
            ∑ w₀ : Fin m → Bool, ∑ b : Bool, ∑ s : Q,
              pathWeight M q₀ (blockToWord w₀) s * M.trans s b q' := by
        intro q₀
        rw [← e.symm.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w₀ _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        have happ : blockToWord (e.symm (w₀, b)) = blockToWord w₀ ++ [b] := by
          refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
          have hilt : i < m + 1 := by simpa using hi1
          simp only [blockToWord_def, List.getElem_ofFn, e, Equiv.coe_fn_symm_mk]
          by_cases him : i < m
          · rw [List.getElem_append_left (by simp [him])]
            have hidx : (⟨i, hilt⟩ : Fin (m + 1)) = Fin.castSucc ⟨i, him⟩ := Fin.ext rfl
            rw [hidx, Fin.snoc_castSucc]
            simp
          · have hieq : i = m := by omega
            subst i
            rw [List.getElem_append_right (by simp)]
            have hidx : (⟨m, hilt⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
            rw [hidx, Fin.snoc_last]
            simp
        rw [happ, pathWeight_append]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [pathWeight_singleton]
      simp_rw [hsplit_w]
      calc ∑ q₀ : Q, M.stat q₀ * ∑ w₀ : Fin m → Bool, ∑ b : Bool, ∑ s : Q,
              pathWeight M q₀ (blockToWord w₀) s * M.trans s b q'
          = ∑ s : Q, ∑ b : Bool,
              (∑ q₀ : Q, M.stat q₀ * ∑ w₀ : Fin m → Bool, pathWeight M q₀ (blockToWord w₀) s) *
                M.trans s b q' := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            have h1 : ∀ w₀ : Fin m → Bool, ∀ q₀ : Q,
                (∑ b : Bool, ∑ s : Q,
                  M.stat q₀ * (pathWeight M q₀ (blockToWord w₀) s * M.trans s b q')) =
                ∑ s : Q, ∑ b : Bool,
                  M.stat q₀ * pathWeight M q₀ (blockToWord w₀) s * M.trans s b q' := by
              intro w₀ q₀
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
              ring
            calc ∑ w₀ : Fin m → Bool, ∑ q₀ : Q, ∑ b : Bool, ∑ s : Q,
                    M.stat q₀ * (pathWeight M q₀ (blockToWord w₀) s * M.trans s b q')
                = ∑ w₀ : Fin m → Bool, ∑ q₀ : Q, ∑ s : Q, ∑ b : Bool,
                    M.stat q₀ * pathWeight M q₀ (blockToWord w₀) s * M.trans s b q' := by
                  refine Finset.sum_congr rfl fun w₀ _ ↦ Finset.sum_congr rfl fun q₀ _ ↦ h1 w₀ q₀
              _ = ∑ q₀ : Q, ∑ w₀ : Fin m → Bool, ∑ s : Q, ∑ b : Bool,
                    M.stat q₀ * pathWeight M q₀ (blockToWord w₀) s * M.trans s b q' :=
                  Finset.sum_comm
              _ = ∑ q₀ : Q, ∑ s : Q, ∑ w₀ : Fin m → Bool, ∑ b : Bool,
                    M.stat q₀ * pathWeight M q₀ (blockToWord w₀) s * M.trans s b q' :=
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
              _ = ∑ s : Q, ∑ q₀ : Q, ∑ w₀ : Fin m → Bool, ∑ b : Bool,
                    M.stat q₀ * pathWeight M q₀ (blockToWord w₀) s * M.trans s b q' :=
                  Finset.sum_comm
              _ = ∑ s : Q, ∑ q₀ : Q, ∑ b : Bool, ∑ w₀ : Fin m → Bool,
                    M.stat q₀ * pathWeight M q₀ (blockToWord w₀) s * M.trans s b q' :=
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
              _ = ∑ s : Q, ∑ b : Bool, ∑ q₀ : Q, ∑ w₀ : Fin m → Bool,
                    M.stat q₀ * pathWeight M q₀ (blockToWord w₀) s * M.trans s b q' :=
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            simp only [Finset.sum_mul]
        _ = ∑ s : Q, ∑ b : Bool, M.stat s * M.trans s b q' := by
            refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            rw [ih s]
        _ = M.stat q' := M.stat_stationary q'
  simp_rw [← Finset.mul_sum]
  exact hstat_step ℓ r

lemma sum_min_le_min_sum {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    ∑ i ∈ s, min (f i) (g i) ≤ min (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  le_min (Finset.sum_le_sum fun _ _ ↦ min_le_left _ _)
    (Finset.sum_le_sum fun _ _ ↦ min_le_right _ _)

lemma sum_min_transOut_le_sum_cylProb {Q : Type*} [Fintype Q]
    (M : LabeledMarkovChain Q) (ℓ : ℕ) :
    (∑ q : Q, M.stat q * min (M.transOut q false) (M.transOut q true)) ≤
      ∑ w : Fin ℓ → Bool,
        min (cylProb M (blockToWord w ++ [false])) (cylProb M (blockToWord w ++ [true])) := by
  classical
  have h1 : (∑ q : Q, M.stat q * min (M.transOut q false) (M.transOut q true)) =
      ∑ s : SnakeState M ℓ,
        (snakeMarkovChain M ℓ).stat s *
          min ((snakeMarkovChain M ℓ).transOut s false)
            ((snakeMarkovChain M ℓ).transOut s true) := by
    have hq_eq : ∀ r : Q,
        M.stat r * min (M.transOut r false) (M.transOut r true) =
        ∑ s : SnakeState M ℓ,
          if s.states (Fin.last ℓ) = r then
            (snakeMarkovChain M ℓ).stat s *
              min ((snakeMarkovChain M ℓ).transOut s false)
                ((snakeMarkovChain M ℓ).transOut s true)
          else 0 := by
      intro r
      rw [← sum_snakeStat_last_eq_stat M ℓ r, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs with hs
      · rw [snakeMarkovChain_transOut, snakeMarkovChain_transOut, hs]
      · simp
    simp_rw [hq_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single (s.states (Fin.last ℓ))]
    · simp
    · intro r _ hne
      exact ite_eq_right hne.symm
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h2 : (∑ s : SnakeState M ℓ,
        (snakeMarkovChain M ℓ).stat s *
          min ((snakeMarkovChain M ℓ).transOut s false)
            ((snakeMarkovChain M ℓ).transOut s true)) =
      ∑ w : Fin ℓ → Bool, ∑ s : SnakeState M ℓ,
        if s.word = w then
          min ((snakeMarkovChain M ℓ).stat s * (snakeMarkovChain M ℓ).transOut s false)
            ((snakeMarkovChain M ℓ).stat s * (snakeMarkovChain M ℓ).transOut s true)
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single s.word]
    · simp only [ite_true, snakeMarkovChain_stat, snakeMarkovChain_transOut]
      exact mul_min_of_nonneg _ _ (snakeStatWeight_nonneg M s.states s.word)
    · intro w _ hne
      exact ite_eq_right hne.symm
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [h1, h2]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  rw [cylProb_blockToWord_append_eq_sum_snake M ℓ w false,
    cylProb_blockToWord_append_eq_sum_snake M ℓ w true]
  have hmin_ite : ∀ s : SnakeState M ℓ,
      (if s.word = w then
        min ((snakeMarkovChain M ℓ).stat s * (snakeMarkovChain M ℓ).transOut s false)
          ((snakeMarkovChain M ℓ).stat s * (snakeMarkovChain M ℓ).transOut s true)
      else 0) =
      min (if s.word = w then
        (snakeMarkovChain M ℓ).stat s * (snakeMarkovChain M ℓ).transOut s false else 0)
        (if s.word = w then
          (snakeMarkovChain M ℓ).stat s * (snakeMarkovChain M ℓ).transOut s true else 0) := by
    intro s
    by_cases hw : s.word = w <;> simp [hw]
  simp_rw [hmin_ite]
  exact sum_min_le_min_sum Finset.univ _ _

/-- Snake Markov-chain lower bound on forward Rauzy complexity (`Lemma~\ref{lem:snake}`). -/
theorem lem_snake {Q : Type*} [Fintype Q] {M : LabeledMarkovChain Q} {x : ℕ → Bool}
    (hx : IsGenericFor x M) :
    lowerRauzyGamma x = upperRauzyGamma x ∧
      ∑ q : Q, M.stat q * min (M.transOut q false) (M.transOut q true) ≤ lowerRauzyGamma x := by
  have hlow_eq_up : ∀ ℓ : ℕ, lowerRauzyGammaLen ℓ x = upperRauzyGammaLen ℓ x :=
    fun ℓ ↦ (hx.lowerRauzyGammaLen_eq ℓ).trans (hx.upperRauzyGammaLen_eq ℓ).symm
  have heq : lowerRauzyGamma x = upperRauzyGamma x :=
    tendsto_nhds_unique (tendsto_lowerRauzyGammaLen x)
      ((tendsto_upperRauzyGammaLen x).congr fun ℓ ↦ (hlow_eq_up ℓ).symm)
  refine ⟨heq, ?_⟩
  refine ge_of_tendsto' (tendsto_lowerRauzyGammaLen x) fun ℓ ↦ ?_
  rw [hx.lowerRauzyGammaLen_eq ℓ]
  exact sum_min_transOut_le_sum_cylProb M ℓ

end Snake

/-! ### 2. Word-Frequency Formulas for `\beta_\ell` and `\gamma_\ell` -/

section Freqs2BetaGamma

/-- Exact formula for `\beta_\ell` and `\gamma_\ell` when `(\ell + 1)`-word frequencies converge
(`Lemma~\ref{lem:freqs2betagamma}`). -/
theorem lem_freqs2betagamma {x : ℕ → Bool} (ℓ : ℕ) {α : List Bool → ℝ}
    (hfreq : ∀ u : List Bool, u.length = ℓ + 1 →
      Tendsto (fun n : ℕ ↦ InfiniteWord.wordFrequency u (List.infPrefix x n))
        atTop (nhds (α u))) :
    lowerRauzyBetaLen ℓ x =
      ∑ w : Fin ℓ → Bool, min (α (false :: blockToWord w)) (α (true :: blockToWord w)) ∧
    upperRauzyBetaLen ℓ x =
      ∑ w : Fin ℓ → Bool, min (α (false :: blockToWord w)) (α (true :: blockToWord w)) ∧
    lowerRauzyGammaLen ℓ x =
      ∑ w : Fin ℓ → Bool,
        min (α (blockToWord w ++ [false])) (α (blockToWord w ++ [true])) ∧
    upperRauzyGammaLen ℓ x =
      ∑ w : Fin ℓ → Bool,
        min (α (blockToWord w ++ [false])) (α (blockToWord w ++ [true])) := by
  have hb := tendsto_rauzyBetaWord_of_tendsto_freq hfreq
  have hg := tendsto_rauzyGammaWord_of_tendsto_freq hfreq
  exact ⟨hb.liminf_eq, hb.limsup_eq, hg.liminf_eq, hg.limsup_eq⟩

end Freqs2BetaGamma

/-! ### 3. The 4-State Example and Separation of `\beta` and `\gamma` -/

section GammaBetaExample

/-- Deterministic transition target state for the 4-state Markov chain of Figure 2. -/
def example4Next (q : Fin 4) (b : Bool) : Fin 4 :=
  match q, b with
  | 0, false => 1
  | 0, true => 3
  | 1, false => 2
  | 1, true => 0
  | 2, false => 3
  | 2, true => 1
  | 3, false => 0
  | 3, true => 2

/-- Scaled transition probability numerator (over denominator `6`) for Figure 2. -/
def example4ProbN (q : Fin 4) (b : Bool) : ℕ :=
  match q, b with
  | 3, false => 2
  | 3, true => 4
  | _, _ => 3

/-- Scaled stationary distribution numerator (over denominator `24`) for Figure 2. -/
def example4StatN (q : Fin 4) : ℕ :=
  match q with
  | 0 => 5
  | 1 => 6
  | 2 => 7
  | 3 => 6

private lemma example4ProbN_sum (q : Fin 4) :
    example4ProbN q false + example4ProbN q true = 6 := by
  fin_cases q <;> decide

private lemma example4StatN_sum : ∑ q : Fin 4, example4StatN q = 24 := by
  decide

private lemma example4StatN_stationary (q' : Fin 4) :
    ∑ q : Fin 4, ∑ b : Bool,
        example4StatN q * (if q' = example4Next q b then example4ProbN q b else 0) =
      6 * example4StatN q' := by
  fin_cases q' <;> decide

/-- The 4-state labeled Markov chain separating `\beta` and `\gamma` (`Figure~\ref{fig:Markovchain}`
and `Section 5`). -/
def example4Chain : LabeledMarkovChain (Fin 4) where
  trans q b q' := if q' = example4Next q b then (example4ProbN q b : ℝ) / 6 else 0
  trans_nonneg q b q' := by
    split_ifs <;> positivity
  trans_sum_one q := by
    rw [Fintype.sum_bool, add_comm]
    simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← add_div]
    have hq := congrArg ((↑) : ℕ → ℝ) (example4ProbN_sum q)
    push_cast at hq
    rw [hq]
    norm_num
  stat q := (example4StatN q : ℝ) / 24
  stat_nonneg q := by positivity
  stat_sum_one := by
    rw [← Finset.sum_div]
    have hq := congrArg ((↑) : ℕ → ℝ) example4StatN_sum
    push_cast at hq
    rw [hq]
    norm_num
  stat_stationary q' := by
    have hq := congrArg ((↑) : ℕ → ℝ) (example4StatN_stationary q')
    have hcast : ∀ q : Fin 4, ∀ b : Bool,
        ((if q' = example4Next q b then example4ProbN q b else 0 : ℕ) : ℝ) / 6 =
        if q' = example4Next q b then (example4ProbN q b : ℝ) / 6 else 0 := by
      intro q b
      split_ifs <;> simp
    have hsum : (∑ q : Fin 4, ∑ b : Bool,
          ((example4StatN q : ℝ) / 24) *
            (if q' = example4Next q b then (example4ProbN q b : ℝ) / 6 else 0)) =
        ((∑ q : Fin 4, ∑ b : Bool,
          example4StatN q * (if q' = example4Next q b then example4ProbN q b else 0) : ℕ) : ℝ) /
          (24 * 6) := by
      simp_rw [← hcast, div_mul_div_comm, ← Finset.sum_div]
      push_cast
      norm_num
    rw [hsum, hq]
    push_cast
    ring

lemma example4Chain_trans (q : Fin 4) (b : Bool) (q' : Fin 4) :
    example4Chain.trans q b q' =
      if q' = example4Next q b then (example4ProbN q b : ℝ) / 6 else 0 := by
  dsimp [example4Chain]

lemma example4Chain_stat (q : Fin 4) :
    example4Chain.stat q = (example4StatN q : ℝ) / 24 := by
  dsimp [example4Chain]

private def example4StateAfter : Fin 4 → List Bool → Fin 4
  | q, [] => q
  | q, b :: w => example4StateAfter (example4Next q b) w

private def example4WordProbN : Fin 4 → List Bool → ℕ
  | _, [] => 1
  | q, b :: w => example4ProbN q b * example4WordProbN (example4Next q b) w

private def example4CylN (w : List Bool) : ℕ :=
  ∑ q : Fin 4, example4StatN q * example4WordProbN q w

private lemma pathWeight_example4Chain (q : Fin 4) (w : List Bool) (q' : Fin 4) :
    pathWeight example4Chain q w q' =
      if q' = example4StateAfter q w then (example4WordProbN q w : ℝ) / (6 : ℝ) ^ w.length
      else 0 := by
  induction w generalizing q with
  | nil =>
    simp only [pathWeight_nil, example4StateAfter, example4WordProbN, List.length_nil, pow_zero,
      Nat.cast_one, div_one]
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 h1.symm).elim
    · exact (h1 h2.symm).elim
    · rfl
  | cons b ws ih =>
    rw [pathWeight_cons]
    simp_rw [ih, example4Chain_trans]
    rw [Finset.sum_eq_single (example4Next q b)]
    · simp only [ite_true, example4StateAfter, example4WordProbN, Nat.cast_mul, List.length_cons,
        pow_succ']
      split_ifs <;> ring
    · intro r _ hne
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma cylProb_example4Chain (w : List Bool) :
    cylProb example4Chain w = (example4CylN w : ℝ) / (24 * (6 : ℝ) ^ w.length) := by
  rw [cylProb_def]
  simp_rw [pathWeight_example4Chain]
  have hterm : ∀ q : Fin 4,
      (∑ q' : Fin 4, example4Chain.stat q *
        if q' = example4StateAfter q w then (example4WordProbN q w : ℝ) / (6 : ℝ) ^ w.length
        else 0) =
      ((example4StatN q * example4WordProbN q w : ℕ) : ℝ) / (24 * (6 : ℝ) ^ w.length) := by
    intro q
    rw [Finset.sum_eq_single (example4StateAfter q w)]
    · simp only [ite_true, example4Chain_stat, Nat.cast_mul]
      ring
    · intro q' _ hne
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  simp_rw [hterm, ← Finset.sum_div, example4CylN, Nat.cast_sum]

private def allWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allWords n).map (false :: ·) ++ (allWords n).map (true :: ·)

private lemma sum_blockToWord_eq_allWords (k : ℕ) (f : List Bool → ℕ) :
    ∑ w : Fin k → Bool, f (blockToWord w) = ((allWords k).map f).sum := by
  induction k generalizing f with
  | zero =>
    have huniq : Unique (Fin 0 → Bool) := inferInstance
    rw [Finset.univ_unique, Finset.sum_singleton]
    have hnil : ∀ w : Fin 0 → Bool, blockToWord w = [] := fun w ↦ by simp [blockToWord_def]
    simp [hnil, allWords]
  | succ m ih =>
    let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
      { toFun := fun a ↦ (a 0, fun j : Fin m ↦ a j.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun a ↦ by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun p ↦ by
          ext1
          · simp
          · funext j; simp }
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    have hcons : ∀ (b : Bool) (w : Fin m → Bool),
        blockToWord (e.symm (b, w)) = b :: blockToWord w := by
      intro b w
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      cases i with
      | zero => simp [blockToWord_def, e]
      | succ j => simp [blockToWord_def, e]
    simp_rw [hcons, allWords, List.map_append, List.sum_append, List.map_map]
    rw [ih (fun u ↦ f (false :: u)), ih (fun u ↦ f (true :: u))]
    rfl

private lemma example4Chain_snake_bound :
    ∑ q : Fin 4, example4Chain.stat q *
        min (example4Chain.transOut q false) (example4Chain.transOut q true) =
      (11 / 24 : ℝ) := by
  have htransOut : ∀ (q : Fin 4) (b : Bool),
      example4Chain.transOut q b = (example4ProbN q b : ℝ) / 6 := by
    intro q b
    rw [LabeledMarkovChain.transOut_def]
    simp [example4Chain_trans]
  simp_rw [htransOut, example4Chain_stat]
  have hterm : ∀ q : Fin 4,
      ((example4StatN q : ℝ) / 24) * min ((example4ProbN q false : ℝ) / 6)
        ((example4ProbN q true : ℝ) / 6) =
      ((example4StatN q * min (example4ProbN q false) (example4ProbN q true) : ℕ) : ℝ) / 144 := by
    intro q
    by_cases hle : example4ProbN q false ≤ example4ProbN q true
    · have hleR : (example4ProbN q false : ℝ) / 6 ≤ (example4ProbN q true : ℝ) / 6 := by
        gcongr
      rw [min_eq_left hleR, min_eq_left hle, Nat.cast_mul]
      ring
    · have hgt : example4ProbN q true ≤ example4ProbN q false := Nat.le_of_not_ge hle
      have hgtR : (example4ProbN q true : ℝ) / 6 ≤ (example4ProbN q false : ℝ) / 6 := by
        gcongr
      rw [min_eq_right hgtR, min_eq_right hgt, Nat.cast_mul]
      ring
  simp_rw [hterm, ← Finset.sum_div, ← Nat.cast_sum]
  have hnat :
      ∑ q : Fin 4, example4StatN q * min (example4ProbN q false) (example4ProbN q true) = 66 := by
    decide
  rw [hnat]
  norm_num

private lemma example4Chain_beta6_eq :
    ∑ w : Fin 6 → Bool,
        min (cylProb example4Chain (false :: blockToWord w))
          (cylProb example4Chain (true :: blockToWord w)) =
      (9503 / 20736 : ℝ) := by
  have hterm : ∀ w : Fin 6 → Bool,
      min (cylProb example4Chain (false :: blockToWord w))
        (cylProb example4Chain (true :: blockToWord w)) =
      ((min (example4CylN (false :: blockToWord w))
        (example4CylN (true :: blockToWord w)) : ℕ) : ℝ) / (24 * (6 : ℝ) ^ 7) := by
    intro w
    rw [cylProb_example4Chain, cylProb_example4Chain, List.length_cons, List.length_cons,
      blockToWord_length, min_div_div_right (by positivity), ← Nat.cast_min]
  simp_rw [hterm, ← Finset.sum_div, ← Nat.cast_sum]
  rw [sum_blockToWord_eq_allWords 6
    (fun u ↦ min (example4CylN (false :: u)) (example4CylN (true :: u)))]
  have hnat :
      ((allWords 6).map fun u ↦ min (example4CylN (false :: u)) (example4CylN (true :: u))).sum =
        3078972 := by
    decide
  rw [hnat]
  norm_num

/-- Witness sequence `x : ℕ → Bool` generic for `example4Chain` satisfying
`\underline{\beta}(x) = \overline{\beta}(x) \le 9503 / 20736 < 11 / 24 \le
\underline{\gamma}(x) = \overline{\gamma}(x)` (`Section 5`, proof of
`Proposition~\ref{prop:gamma-beta}`). -/
theorem prop_gamma_beta_witness :
    ∃ x : ℕ → Bool,
      lowerRauzyBeta x = upperRauzyBeta x ∧
      lowerRauzyGamma x = upperRauzyGamma x ∧
      lowerRauzyBeta x ≤ 9503 / 20736 ∧
      (11 / 24 : ℝ) ≤ lowerRauzyGamma x ∧
      lowerRauzyBeta x < lowerRauzyGamma x := by
  obtain ⟨x, hx⟩ := exists_generic_seq example4Chain
  have hbeta_eq : ∀ ℓ : ℕ, lowerRauzyBetaLen ℓ x = upperRauzyBetaLen ℓ x :=
    fun ℓ ↦ (hx.lowerRauzyBetaLen_eq ℓ).trans (hx.upperRauzyBetaLen_eq ℓ).symm
  have hbeta : lowerRauzyBeta x = upperRauzyBeta x :=
    tendsto_nhds_unique (tendsto_lowerRauzyBetaLen x)
      ((tendsto_upperRauzyBetaLen x).congr fun ℓ ↦ (hbeta_eq ℓ).symm)
  obtain ⟨hgamma, hsnake⟩ := lem_snake hx
  rw [example4Chain_snake_bound] at hsnake
  have hbeta6_eq : lowerRauzyBetaLen 6 x = 9503 / 20736 := by
    rw [hx.lowerRauzyBetaLen_eq 6, example4Chain_beta6_eq]
  have hbeta_le : lowerRauzyBeta x ≤ 9503 / 20736 := by
    have h1 : Antitone (fun ℓ : ℕ ↦ lowerRauzyBetaLen ℓ x) :=
      antitone_nat_of_succ_le (fun ℓ ↦ lowerRauzyBetaLen_antitone ℓ x)
    have hbd : ∀ ℓ ≥ 6, lowerRauzyBetaLen ℓ x ≤ 9503 / 20736 := by
      intro ℓ hℓ
      exact (h1 hℓ).trans hbeta6_eq.le
    exact liminf_le_of_le (isBoundedUnder_ge_of_ge fun ℓ ↦ (lowerRauzyBetaLen_bounds ℓ x).1)
      (fun b hb ↦ by
        obtain ⟨N, hN⟩ := eventually_atTop.1 hb
        exact (hN (max N 6) (le_max_left _ _)).trans (hbd (max N 6) (le_max_right _ _)))
  refine ⟨x, hbeta, hgamma, hbeta_le, hsnake, by linarith⟩

/-- The forward and backward Rauzy complexity functions are distinct:
`\underline{\beta} \ne \underline{\gamma}` and `\overline{\beta} \ne \overline{\gamma}`
(`Proposition~\ref{prop:gamma-beta}`). -/
theorem prop_gamma_beta :
    lowerRauzyBeta ≠ lowerRauzyGamma ∧ upperRauzyBeta ≠ upperRauzyGamma := by
  obtain ⟨x, hbeta, hgamma, _, _, hlt⟩ := prop_gamma_beta_witness
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congrFun h x
    linarith
  · have := congrFun h x
    linarith

end GammaBetaExample

end Papers.arxiv_2406_18383
