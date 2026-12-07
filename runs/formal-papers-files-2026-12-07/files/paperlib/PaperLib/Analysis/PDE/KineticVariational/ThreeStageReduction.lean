module

public import PaperLib.Analysis.PDE.KineticVariational.ActionReduction

import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Stage Action Reduction and Simplex Compactness Representation

Proves the three-stage variational reduction of `PDE.seqHopfLax`, the rescaled compact simplex
representation over `PDE.unitSimplex3`, its `T = 0` relaxed initial-trace limit, and strict
interiority of the optimal two-stage duration `s0 + s1 < T` at `v = 0` whenever `0` is the unique
velocity minimizer.
-/

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators

namespace PDE

universe u

/-- Three-stage reduced jump cost functional on normed phase space `E`. -/
@[expose]
public def threeStageObjective {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ_in : E → E → ℝ) (x v : E) (s0 s1 s2 : ℝ) (w0 w1 : E) : ℝ :=
  φ_in (x - (s0 • w0 + s1 • w1 + s2 • v)) w0 + ‖w1‖ ^ 2 / 2 + ‖v‖ ^ 2 / 2 + s0 + s1 + s2

/-- Definitional unfolding of `PDE.threeStageObjective`. -/
public theorem threeStageObjective_def {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ_in : E → E → ℝ) :
    threeStageObjective φ_in = fun x v s0 s1 s2 w0 w1 ↦
      φ_in (x - (s0 • w0 + s1 • w1 + s2 • v)) w0 + ‖w1‖ ^ 2 / 2 + ‖v‖ ^ 2 / 2 + s0 + s1 + s2 :=
  rfl

/-- Pointwise evaluation of `PDE.threeStageObjective`. -/
@[simp]
public theorem threeStageObjective_apply {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ_in : E → E → ℝ) (x v : E) (s0 s1 s2 : ℝ) (w0 w1 : E) :
    threeStageObjective φ_in x v s0 s1 s2 w0 w1 =
      φ_in (x - (s0 • w0 + s1 • w1 + s2 • v)) w0 + ‖w1‖ ^ 2 / 2 + ‖v‖ ^ 2 / 2 + s0 + s1 + s2 :=
  rfl

/-- Coercivity bound on `(w0, w1)` for `threeStageObjective`. -/
public theorem norm_vel_le_of_threeStageObjective_le {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ_in : E → E → ℝ} {M s0 s1 s2 : ℝ} {x v w0 w1 : E}
    (hφ : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M)
    (hs0 : 0 ≤ s0) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2)
    (hbound : threeStageObjective φ_in x v s0 s1 s2 w0 w1 ≤ M + ‖v‖ ^ 2 / 2 + 1) :
    ‖w0‖ ≤ Real.sqrt (4 * M + ‖v‖ ^ 2 + 2) ∧ ‖w1‖ ≤ Real.sqrt (4 * M + ‖v‖ ^ 2 + 2) := by
  have h0 := (abs_le.mp (hφ (x - (s0 • w0 + s1 • w1 + s2 • v)) w0)).1
  rw [threeStageObjective] at hbound
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (norm_nonneg w0)]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖w1‖, sq_nonneg ‖v‖])
  · rw [← Real.sqrt_sq (norm_nonneg w1)]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖w0‖, sq_nonneg ‖v‖])

private lemma zero_jumps_seq_eq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {n : ℕ} (t : Fin (n + 1) → ℝ) (w : Fin (n + 1) → E)
    (ht0 : t 0 = 0) (hN : n = 0) (y : E) :
    w 0 = w (Fin.last n) ∧
      endPosSeq T y t w = y + T • w (Fin.last n) ∧
      strictJumpAction T t w = (if ‖w (Fin.last n)‖ ≠ 0 then 1 else 0) * T := by
  subst hN
  have h0 : (0 : Fin 1) = Fin.last 0 := rfl
  refine ⟨rfl, ?_, ?_⟩
  · rw [endPosSeq_apply, Fin.sum_univ_one, h0, segDurSeq_last, ← h0, ht0, sub_zero]
  · rw [strictJumpAction_apply, Finset.sum_eq_zero (fun k _ ↦ Fin.elim0 k), Fin.sum_univ_one,
      h0, segDurSeq_last, ← h0, ht0, sub_zero]
    ring

private lemma threeStageObjective_le_of_seq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ_in : E → E → ℝ} {T : ℝ} {y x v : E} {n : ℕ} (hN : 0 < n)
    {t : Fin (n + 1) → ℝ} {w : Fin (n + 1) → E}
    (ht0 : t 0 = 0) (hmono : StrictMono t) (hlast : t (Fin.last n) ≤ T)
    (hx : endPosSeq T y t w = x) (hv : w (Fin.last n) = v) :
    ∃ (s0 s1 s2 : ℝ) (w0 w1 : E),
      0 ≤ s0 ∧ 0 ≤ s1 ∧ 0 ≤ s2 ∧ s0 + s1 + s2 ≤ T ∧
      threeStageObjective φ_in x v s0 s1 s2 w0 w1 ≤ φ_in y (w 0) + strictJumpAction T t w := by
  classical
  obtain ⟨N, hN_eq⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let idx : Fin N → Fin (n + 1) := fun k ↦ ⟨k.val + 1, by omega⟩
  have hsum_real : ∀ g : Fin (n + 1) → ℝ,
      ∑ j, g j = g 0 + (∑ k : Fin N, g (idx k)) + g (Fin.last n) := by
    intro g
    let e : Fin (N + 2) ≃ Fin (n + 1) := finCongr (by omega)
    rw [← e.sum_comp, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have he0 : e 0 = 0 := rfl
    have hel : e (Fin.last N).succ = Fin.last n := Fin.ext (by simp [e])
    rw [he0, hel, add_assoc]
    rfl
  have hsum_vec : ∀ g : Fin (n + 1) → E,
      ∑ j, g j = g 0 + (∑ k : Fin N, g (idx k)) + g (Fin.last n) := by
    intro g
    let e : Fin (N + 2) ≃ Fin (n + 1) := finCongr (by omega)
    rw [← e.sum_comp, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have he0 : e 0 = 0 := rfl
    have hel : e (Fin.last N).succ = Fin.last n := Fin.ext (by simp [e])
    rw [he0, hel, add_assoc]
    rfl
  let I := Finset.univ.filter fun k : Fin N ↦ w (idx k) ≠ 0
  let s0 : ℝ := if w 0 ≠ 0 then segDurSeq T t 0 else 0
  let s1 : ℝ := ∑ k ∈ I, segDurSeq T t (idx k)
  let d1 : E := ∑ k ∈ I, segDurSeq T t (idx k) • w (idx k)
  let w1 : E := s1⁻¹ • d1
  let s2 : ℝ := if w (Fin.last n) ≠ 0 then segDurSeq T t (Fin.last n) else 0
  have hs0_nn : 0 ≤ s0 := by
    dsimp only [s0]
    split_ifs
    · exact segDurSeq_nonneg hmono.monotone hlast 0
    · exact le_rfl
  have hs1_nn : 0 ≤ s1 := Finset.sum_nonneg fun k _ ↦ segDurSeq_nonneg hmono.monotone hlast (idx k)
  have hs2_nn : 0 ≤ s2 := by
    dsimp only [s2]
    split_ifs
    · exact segDurSeq_nonneg hmono.monotone hlast (Fin.last n)
    · exact le_rfl
  have htr_eq :
      s0 + s1 + s2 =
        ∑ j : Fin (n + 1), (if ‖w j‖ ≠ 0 then (1 : ℝ) else 0) * segDurSeq T t j := by
    rw [hsum_real]
    simp only [s0, s1, s2, I, Finset.sum_filter, ite_mul, one_mul, zero_mul, norm_ne_zero_iff]
  have hs_sum : s0 + s1 + s2 ≤ T := by
    refine htr_eq.le.trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (sum_segDurSeq ht0))
    split_ifs
    · linarith [segDurSeq_nonneg hmono.monotone hlast j]
    · linarith [segDurSeq_nonneg hmono.monotone hlast j]
  have hdisp_mid : s1 • w1 = d1 := by
    by_cases hs1_z : s1 = 0
    · rw [hs1_z, zero_smul]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hdk0 : segDurSeq T t (idx k) = 0 :=
        le_antisymm
          (hs1_z ▸ Finset.single_le_sum
            (fun j _ ↦ segDurSeq_nonneg hmono.monotone hlast (idx j)) hk)
          (segDurSeq_nonneg hmono.monotone hlast (idx k))
      rw [hdk0, zero_smul]
    · dsimp only [w1]
      rw [smul_smul, mul_inv_cancel₀ hs1_z, one_smul]
  have hy_eq : x - (s0 • w 0 + s1 • w1 + s2 • v) = y := by
    have hI : ∑ k : Fin N, segDurSeq T t (idx k) • w (idx k) = d1 := by
      simp only [d1, I, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : w (idx k) = 0
      · simp [hk]
      · simp [hk]
    have hsmul : ∀ (u : E) (d : ℝ), (if u ≠ 0 then d else 0) • u = d • u := by
      intro u d
      by_cases hu : u = 0
      · simp [hu]
      · simp [hu]
    rw [← hx, endPosSeq_apply, hsum_vec, hI, ← hv, hdisp_mid]
    dsimp only [s0, s2]
    rw [hsmul, hsmul]
    abel
  have hw1_sq : ‖w1‖ ^ 2 ≤ ∑ k ∈ I, ‖w (idx k)‖ ^ 2 := by
    rcases I.eq_empty_or_nonempty with hI_emp | hI_ne
    · have hs1_z : s1 = 0 := by simp [s1, hI_emp]
      have hw1_z : w1 = 0 := by simp [w1, hs1_z]
      rw [hw1_z, norm_zero, hI_emp, Finset.sum_empty]
      norm_num
    · by_cases hs1_z : s1 = 0
      · have hw1_z : w1 = 0 := by simp [w1, hs1_z]
        rw [hw1_z, norm_zero]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      · have hs1_pos : 0 < s1 := lt_of_le_of_ne hs1_nn (Ne.symm hs1_z)
        obtain ⟨k_max, hk_mem, hk_ge⟩ := I.exists_max_image (fun k ↦ ‖w (idx k)‖) hI_ne
        have hd1_norm : ‖d1‖ ≤ s1 * ‖w (idx k_max)‖ := by
          calc
            ‖d1‖ ≤ ∑ k ∈ I, ‖segDurSeq T t (idx k) • w (idx k)‖ := norm_sum_le I _
            _ = ∑ k ∈ I, segDurSeq T t (idx k) * ‖w (idx k)‖ := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [norm_smul, Real.norm_eq_abs,
                  abs_of_nonneg (segDurSeq_nonneg hmono.monotone hlast (idx k))]
            _ ≤ ∑ k ∈ I, segDurSeq T t (idx k) * ‖w (idx k_max)‖ :=
                Finset.sum_le_sum fun k hk ↦
                  mul_le_mul_of_nonneg_left (hk_ge k hk)
                    (segDurSeq_nonneg hmono.monotone hlast (idx k))
            _ = s1 * ‖w (idx k_max)‖ := by rw [← Finset.sum_mul]
        have hw1_norm : ‖w1‖ ≤ ‖w (idx k_max)‖ := by
          dsimp only [w1]
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs1_pos, inv_mul_le_iff₀ hs1_pos]
          exact hd1_norm
        have hw1_le_max : ‖w1‖ ^ 2 ≤ ‖w (idx k_max)‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hw1_norm 2
        exact hw1_le_max.trans
          (Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖w (idx k)‖) hk_mem)
  have hsq_sum : ‖w1‖ ^ 2 + ‖v‖ ^ 2 ≤ ∑ j : Fin n, ‖w j.succ‖ ^ 2 := by
    let e : Fin (N + 1) ≃ Fin n := finCongr hN_eq.symm
    have hsplit : ∑ j : Fin n, ‖w j.succ‖ ^ 2 = (∑ k : Fin N, ‖w (idx k)‖ ^ 2) + ‖v‖ ^ 2 := by
      rw [← e.sum_comp, Fin.sum_univ_castSucc]
      have hl : (e (Fin.last N)).succ = Fin.last n := Fin.ext (by simp [e, hN_eq])
      rw [hl, hv]
      rfl
    have hsub : ∑ k ∈ I, ‖w (idx k)‖ ^ 2 ≤ ∑ k : Fin N, ‖w (idx k)‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun k ↦ sq_nonneg ‖w (idx k)‖
    linarith
  refine ⟨s0, s1, s2, w 0, w1, hs0_nn, hs1_nn, hs2_nn, hs_sum, ?_⟩
  rw [threeStageObjective_apply, hy_eq, strictJumpAction_apply, ← htr_eq]
  linarith

private lemma seqHopfLax_le_threeStageObjective_of_pos {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ_in : E → E → ℝ} {M T s0 s1 s2 : ℝ}
    (hφ : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M)
    (hs0 : 0 < s0) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (hsum : s0 + s1 + s2 ≤ T)
    (x v w0 w1 : E) :
    seqHopfLax φ_in T x v ≤ threeStageObjective φ_in x v s0 s1 s2 w0 w1 := by
  classical
  let y := x - (s0 • w0 + s1 • w1 + s2 • v)
  let t : Fin 4 → ℝ := ![0, s0, s0 + s1, T - s2]
  let w : Fin 4 → E := ![w0, w1, 0, v]
  have hmono : Monotone t := by
    intro i j hij
    fin_cases i
    · fin_cases j
      · exact le_rfl
      · exact hs0.le
      · change 0 ≤ s0 + s1
        linarith
      · change 0 ≤ T - s2
        linarith
    · fin_cases j
      · exact absurd hij (by decide)
      · exact le_rfl
      · change s0 ≤ s0 + s1
        linarith
      · change s0 ≤ T - s2
        linarith
    · fin_cases j
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact le_rfl
      · change s0 + s1 ≤ T - s2
        linarith
    · fin_cases j
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact le_rfl
  have hlast : t (Fin.last 3) ≤ T := by
    change T - s2 ≤ T
    linarith
  have hdur0 : 0 < segDurSeq T t 0 := by
    have hc : (0 : Fin 4) = (0 : Fin 3).castSucc := rfl
    rw [hc, segDurSeq_castSucc]
    change s0 - 0 > 0
    linarith
  obtain ⟨n, t', w', ht'0, hmono', hlast', hw', hpos', hend', hinit', hact'⟩ :=
    exists_collapse_monotone_seq y t w rfl hmono hlast
  have hend_pos : endPosSeq T y t' w' = x := by
    have hd0 : segDurSeq T t 0 = s0 := by
      have hc : (0 : Fin 4) = (0 : Fin 3).castSucc := rfl
      rw [hc, segDurSeq_castSucc]
      exact sub_zero s0
    have hd1 : segDurSeq T t 1 = s1 := by
      have hc : (1 : Fin 4) = (1 : Fin 3).castSucc := rfl
      rw [hc, segDurSeq_castSucc]
      change s0 + s1 - s0 = s1
      ring
    have hw_2 : w 2 = 0 := rfl
    have hd3 : segDurSeq T t 3 = s2 := by
      have hl : (3 : Fin 4) = Fin.last 3 := rfl
      rw [hl, segDurSeq_last]
      change T - (T - s2) = s2
      ring
    have hw_0 : w 0 = w0 := rfl
    have hw_1 : w 1 = w1 := rfl
    have hw_3 : w 3 = v := rfl
    rw [hpos', endPosSeq_apply, Fin.sum_univ_four, hd0, hd1, hw_2, smul_zero, hd3, hw_0, hw_1, hw_3]
    dsimp only [y]
    abel
  have hend_vel : w' (Fin.last n) = v := hend'
  have hinit_vel : w' 0 = w0 := hinit' hdur0
  have hraw_le : rawJumpAction T t w ≤ ‖w1‖ ^ 2 / 2 + ‖v‖ ^ 2 / 2 + s0 + s1 + s2 := by
    rw [rawJumpAction_apply, Fin.sum_univ_three, Fin.sum_univ_four]
    have hc0 : (0 : Fin 4) = (0 : Fin 3).castSucc := rfl
    have hc1 : (1 : Fin 4) = (1 : Fin 3).castSucc := rfl
    have hc2 : (2 : Fin 4) = (2 : Fin 3).castSucc := rfl
    have hl3 : (3 : Fin 4) = Fin.last 3 := rfl
    rw [hc0, segDurSeq_castSucc, hc1, segDurSeq_castSucc, hc2, segDurSeq_castSucc,
      hl3, segDurSeq_last]
    have hj0 : (if w (0 : Fin 3).castSucc ≠ w (0 : Fin 3).succ then
        ‖w (0 : Fin 3).succ‖ ^ 2 else 0) ≤ ‖w1‖ ^ 2 := by
      have hw01 : w (0 : Fin 3).succ = w1 := rfl
      rw [hw01]
      split_ifs
      · exact le_rfl
      · positivity
    have hj1 : (if w (1 : Fin 3).castSucc ≠ w (1 : Fin 3).succ then
        ‖w (1 : Fin 3).succ‖ ^ 2 else 0) = 0 := by
      have hw12 : w (1 : Fin 3).succ = 0 := rfl
      rw [hw12, norm_zero]
      simp
    have hj2 : (if w (2 : Fin 3).castSucc ≠ w (2 : Fin 3).succ then
        ‖w (2 : Fin 3).succ‖ ^ 2 else 0) ≤ ‖v‖ ^ 2 := by
      have hw23 : w (2 : Fin 3).succ = v := rfl
      rw [hw23]
      split_ifs
      · exact le_rfl
      · positivity
    have hr0 : (if ‖w (0 : Fin 3).castSucc‖ ≠ 0 then (1 : ℝ) else 0) *
        (t (0 : Fin 3).succ - t (0 : Fin 3).castSucc) ≤ s0 := by
      have ht01 : t (0 : Fin 3).succ - t (0 : Fin 3).castSucc = s0 := sub_zero s0
      rw [ht01]
      split_ifs
      · linarith
      · linarith
    have hr1 : (if ‖w (1 : Fin 3).castSucc‖ ≠ 0 then (1 : ℝ) else 0) *
        (t (1 : Fin 3).succ - t (1 : Fin 3).castSucc) ≤ s1 := by
      have ht12 : t (1 : Fin 3).succ - t (1 : Fin 3).castSucc = s0 + s1 - s0 := rfl
      rw [ht12, add_sub_cancel_left]
      split_ifs
      · linarith
      · linarith
    have hr2 : (if ‖w (2 : Fin 3).castSucc‖ ≠ 0 then (1 : ℝ) else 0) *
        (t (2 : Fin 3).succ - t (2 : Fin 3).castSucc) = 0 := by
      have hw20 : w (2 : Fin 3).castSucc = 0 := rfl
      rw [hw20, norm_zero]
      simp
    have hr3 : (if ‖w (Fin.last 3)‖ ≠ 0 then (1 : ℝ) else 0) * (T - t (Fin.last 3)) ≤ s2 := by
      have ht3 : T - t (Fin.last 3) = T - (T - s2) := rfl
      rw [ht3, sub_sub_cancel]
      split_ifs
      · linarith
      · linarith
    linarith
  have hle := seqHopfLax_le_of_seq (T := T) (y := y) hφ ht'0 hmono' hlast' hw' hend_pos hend_vel
  rw [hinit_vel] at hle
  rw [threeStageObjective]
  linarith

private lemma seqHopfLax_le_threeStageObjective {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ_in : E → E → ℝ} (hcont : Continuous (Function.uncurry φ_in))
    {M T s0 s1 s2 : ℝ} (hφ : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M)
    (hT : 0 < T) (hs0 : 0 ≤ s0) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (hsum : s0 + s1 + s2 ≤ T)
    (x v w0 w1 : E) :
    seqHopfLax φ_in T x v ≤ threeStageObjective φ_in x v s0 s1 s2 w0 w1 := by
  rcases eq_or_lt_of_le hs0 with rfl | hs0_pos
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let y := x - ((0 : ℝ) • w0 + s1 • w1 + s2 • v)
    have hcy : ContinuousAt (fun z : E ↦ φ_in z w0) y :=
      (hcont.comp (continuous_id.prodMk continuous_const)).continuousAt
    obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp hcy (ε / 2) (half_pos hε)
    let u_drift : E := T⁻¹ • (s1 • w1 + s2 • v) - w0
    let K : ℝ := ‖u_drift‖ + 1
    have hK_pos : 0 < K := by positivity
    let δ : ℝ := min (T / 2) (min (ε / 2) (η / (2 * K)))
    have hδ_pos : 0 < δ :=
      lt_min (half_pos hT) (lt_min (half_pos hε) (div_pos hη (by positivity)))
    have hδ_T : δ ≤ T / 2 := min_le_left _ _
    have hδ_eps : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_eta : δ ≤ η / (2 * K) := (min_le_right _ _).trans (min_le_right _ _)
    let r : ℝ := (T - δ) / T
    have hr0 : 0 ≤ r := div_nonneg (by linarith) hT.le
    have hr1 : r ≤ 1 := (div_le_one hT).mpr (by linarith)
    have hsum' : δ + r * s1 + r * s2 ≤ T := by
      have hrT : r * T = T - δ := div_mul_cancel₀ (T - δ) hT.ne'
      have hs12 : s1 + s2 ≤ T := by linarith
      linarith [mul_le_mul_of_nonneg_left hs12 hr0]
    have hle' := seqHopfLax_le_threeStageObjective_of_pos hφ hδ_pos
      (mul_nonneg hr0 hs1) (mul_nonneg hr0 hs2) hsum' x v w0 w1
    let y' := x - (δ • w0 + (r * s1) • w1 + (r * s2) • v)
    have hy_diff : y' - y = δ • u_drift := by
      dsimp only [y', y, u_drift, r]
      have h1mr : 1 - (T - δ) / T = δ * T⁻¹ := by
        field_simp [hT.ne']
        ring
      have hcalc :
          x - (δ • w0 + ((T - δ) / T * s1) • w1 + ((T - δ) / T * s2) • v) -
              (x - ((0 : ℝ) • w0 + s1 • w1 + s2 • v)) =
            (1 - (T - δ) / T) • (s1 • w1 + s2 • v) - δ • w0 := by
        simp only [zero_smul, zero_add]
        module
      rw [hcalc, h1mr, mul_smul, smul_sub]
    have hdist : dist y' y < η := by
      rw [dist_eq_norm, hy_diff, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
      have hu_le : ‖u_drift‖ ≤ K := by
        dsimp only [K]
        linarith
      have h1 : δ * ‖u_drift‖ ≤ δ * K := mul_le_mul_of_nonneg_left hu_le hδ_pos.le
      have h2 : δ * K ≤ η / 2 :=
        (mul_le_mul_of_nonneg_right hδ_eta hK_pos.le).trans_eq (by field_simp [hK_pos.ne'])
      linarith [half_lt_self hη]
    have hphi_lt := hη_ball hdist
    rw [Real.dist_eq] at hphi_lt
    dsimp only [y', y] at hphi_lt
    rw [threeStageObjective] at hle' ⊢
    linarith [(abs_lt.mp hphi_lt).2, mul_le_of_le_one_left hs1 hr1,
      mul_le_of_le_one_left hs2 hr1]
  · exact seqHopfLax_le_threeStageObjective_of_pos hφ hs0_pos hs1 hs2 hsum x v w0 w1

/-- Three-stage variational representation of `seqHopfLax` for `0 < T`: `seqHopfLax φ_in T x v`
equals the minimum of continuous free-transport cost `φ_in (x - T • v) v + T` and the infimum of
`threeStageObjective`. -/
public theorem seqHopfLax_eq_min_free_and_threeStage {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ_in : E → E → ℝ} (hcont : Continuous (Function.uncurry φ_in))
    {M T : ℝ} (hφ : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M)
    (hT : 0 < T) (x v : E) :
    seqHopfLax φ_in T x v =
      min (φ_in (x - T • v) v + T)
        (sInf { c : ℝ | ∃ (s0 s1 s2 : ℝ) (w0 w1 : E),
          0 ≤ s0 ∧ 0 ≤ s1 ∧ 0 ≤ s2 ∧ s0 + s1 + s2 ≤ T ∧
          c = threeStageObjective φ_in x v s0 s1 s2 w0 w1 }) := by
  let S3 : Set ℝ := { c : ℝ | ∃ (s0 s1 s2 : ℝ) (w0 w1 : E),
    0 ≤ s0 ∧ 0 ≤ s1 ∧ 0 ≤ s2 ∧ s0 + s1 + s2 ≤ T ∧
    c = threeStageObjective φ_in x v s0 s1 s2 w0 w1 }
  have hS3_ne : S3.Nonempty :=
    ⟨threeStageObjective φ_in x v 0 0 0 0 0, 0, 0, 0, 0, 0,
      le_rfl, le_rfl, le_rfl, by linarith, rfl⟩
  have hS3_bdd : BddBelow S3 := by
    refine ⟨-M + ‖v‖ ^ 2 / 2, ?_⟩
    rintro _ ⟨s0, s1, s2, w0, w1, _, _, _, _, rfl⟩
    have h0 := (abs_le.mp (hφ (x - (s0 • w0 + s1 • w1 + s2 • v)) w0)).1
    rw [threeStageObjective]
    linarith [sq_nonneg ‖w0‖, sq_nonneg ‖w1‖]
  refine le_antisymm ?_ ?_
  · refine le_min ?_ (le_csInf hS3_ne ?_)
    · have hstep := seqHopfLax_le_free_step hφ le_rfl hT.le x v
      rw [zero_add, seqHopfLax_zero] at hstep
      refine hstep.trans ?_
      split_ifs
      · linarith
      · linarith
    · rintro _ ⟨s0, s1, s2, w0, w1, hs0, hs1, hs2, hsum, rfl⟩
      exact seqHopfLax_le_threeStageObjective hcont hφ hT hs0 hs1 hs2 hsum x v w0 w1
  · conv_rhs => rw [seqHopfLax_apply, ite_eq_left_iff.mpr fun hn ↦ absurd hT.le hn]
    refine le_csInf (seqHopfLax_set_nonempty hT.le φ_in x v) ?_
    rintro _ ⟨y, n, t, w, ht0, hmono, hlast, _, hx, hv, rfl⟩
    rcases Nat.eq_zero_or_pos n with hN0 | hN_pos
    · obtain ⟨hw0, hend, hact⟩ := zero_jumps_seq_eq (T := T) t w ht0 hN0 y
      rw [hv] at hw0 hend hact
      have hy_eq : y = x - T • v := by
        rw [← hx, hend, add_sub_cancel_right]
      by_cases hv0 : v = 0
      · subst hv0
        rw [hy_eq, hw0, hact]
        simp only [smul_zero, sub_zero, norm_zero, ne_eq, not_true_eq_false, ↓reduceIte,
          zero_mul, add_zero]
        have hmem0 : φ_in x 0 ∈ S3 := by
          refine ⟨0, 0, 0, 0, 0, le_rfl, le_rfl, le_rfl, by linarith, ?_⟩
          simp [threeStageObjective]
        exact (min_le_right _ _).trans (csInf_le hS3_bdd hmem0)
      · rw [hy_eq, hw0, hact, ite_eq_left_iff.mpr fun hn ↦ absurd (norm_ne_zero_iff.mpr hv0) hn,
          one_mul]
        exact min_le_left _ _
    · obtain ⟨s0, s1, s2, w0, w1, hs0, hs1, hs2, hsum, hle⟩ :=
        threeStageObjective_le_of_seq (φ_in := φ_in) hN_pos ht0 hmono hlast hx hv
      exact (min_le_right _ _).trans ((csInf_le hS3_bdd
        ⟨s0, s1, s2, w0, w1, hs0, hs1, hs2, hsum, rfl⟩).trans hle)

/-- Standard unit three-simplex `{(a0, a1, a2) ∈ [0, 1]³ | a0 + a1 + a2 ≤ 1}`. -/
@[expose]
public def unitSimplex3 : Set (ℝ × ℝ × ℝ) :=
  (Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∩ { a | a.1 + a.2.1 + a.2.2 ≤ 1 }

/-- Definitional unfolding of `PDE.unitSimplex3`. -/
public theorem unitSimplex3_def :
    unitSimplex3 =
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∩ { a | a.1 + a.2.1 + a.2.2 ≤ 1 } :=
  rfl

/-- Compactness of `unitSimplex3`. -/
public theorem isCompact_unitSimplex3 : IsCompact unitSimplex3 :=
  (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
    (isClosed_le ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
      (continuous_snd.comp continuous_snd)) continuous_const)

/-- The origin `(0, 0, 0)` belongs to `unitSimplex3`. -/
public theorem zero_mem_unitSimplex3 : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ unitSimplex3 := by
  simp [unitSimplex3]

/-- Identification of the three-stage infimum at `0 < T` with the infimum over the fixed bounded
parameter set `unitSimplex3 ×ˢ closedBall 0 R ×ˢ closedBall 0 R` whenever `‖v‖ ≤ V` and
`R = √(4 * max M 0 + V ^ 2 + 2)`. -/
public theorem sInf_threeStage_eq_sInf_unitSimplex3 {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ_in : E → E → ℝ} {M T V : ℝ}
    (hφ : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M)
    (hT : 0 < T) (x : E) {v : E} (hv : ‖v‖ ≤ V) (_hV : 0 ≤ V) :
    let R := Real.sqrt (4 * max M 0 + V ^ 2 + 2)
    let K : Set ((ℝ × ℝ × ℝ) × E × E) :=
      unitSimplex3 ×ˢ Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R
    let G : ((ℝ × ℝ × ℝ) × E × E) → ℝ := fun q ↦
      threeStageObjective φ_in x v (T * q.1.1) (T * q.1.2.1) (T * q.1.2.2) q.2.1 q.2.2
    sInf { c : ℝ | ∃ (s0 s1 s2 : ℝ) (w0 w1 : E),
      0 ≤ s0 ∧ 0 ≤ s1 ∧ 0 ≤ s2 ∧ s0 + s1 + s2 ≤ T ∧
      c = threeStageObjective φ_in x v s0 s1 s2 w0 w1 } = sInf (G '' K) := by
  intro R K G
  let M' := max M 0
  have hM' : 0 ≤ M' := le_max_right M 0
  have hφ' : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M' :=
    fun z w ↦ (hφ z w).trans (le_max_left M 0)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hv_sq : ‖v‖ ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv 2
  have hR_mono : Real.sqrt (4 * M' + ‖v‖ ^ 2 + 2) ≤ R :=
    Real.sqrt_le_sqrt (by linarith)
  let S3 : Set ℝ := { c : ℝ | ∃ (s0 s1 s2 : ℝ) (w0 w1 : E),
    0 ≤ s0 ∧ 0 ≤ s1 ∧ 0 ≤ s2 ∧ s0 + s1 + s2 ≤ T ∧
    c = threeStageObjective φ_in x v s0 s1 s2 w0 w1 }
  let q₀ : (ℝ × ℝ × ℝ) × E × E := (((0 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : E), (0 : E))
  have hq₀K : q₀ ∈ K := by
    refine ⟨zero_mem_unitSimplex3, ?_, ?_⟩
    · simp [q₀, hR_nn]
    · simp [q₀, hR_nn]
  have hS3_bdd : BddBelow S3 := by
    refine ⟨-M' + ‖v‖ ^ 2 / 2, ?_⟩
    rintro _ ⟨s0, s1, s2, w0, w1, _, _, _, _, rfl⟩
    have h0 := (abs_le.mp (hφ' (x - (s0 • w0 + s1 • w1 + s2 • v)) w0)).1
    rw [threeStageObjective]
    linarith [sq_nonneg ‖w0‖, sq_nonneg ‖w1‖]
  have hGK_sub : G '' K ⊆ S3 := by
    rintro _ ⟨⟨⟨a0, a1, a2⟩, w0, w1⟩, hmem, rfl⟩
    have ha_simp : (a0, a1, a2) ∈ unitSimplex3 := hmem.1
    rw [unitSimplex3] at ha_simp
    rcases ha_simp with ⟨⟨⟨ha0, _⟩, ⟨ha1, _⟩, ⟨ha2, _⟩⟩, hsum_a⟩
    dsimp only at ha0 ha1 ha2 hsum_a
    refine ⟨T * a0, T * a1, T * a2, w0, w1, mul_nonneg hT.le ha0, mul_nonneg hT.le ha1,
      mul_nonneg hT.le ha2, ?_, rfl⟩
    calc
      T * a0 + T * a1 + T * a2 = T * (a0 + a1 + a2) := by ring
      _ ≤ T * 1 := mul_le_mul_of_nonneg_left hsum_a hT.le
      _ = T := mul_one T
  have hGK_bdd : BddBelow (G '' K) := hS3_bdd.mono hGK_sub
  have hGq₀_le : G q₀ ≤ M' + ‖v‖ ^ 2 / 2 := by
    have h0 := (abs_le.mp (hφ' x 0)).2
    rw [norm_zero] at h0
    dsimp only [G, q₀, threeStageObjective]
    simp only [mul_zero, zero_smul, add_zero, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div]
    linarith
  refine le_antisymm (csInf_le_csInf hS3_bdd ⟨G q₀, Set.mem_image_of_mem G hq₀K⟩ hGK_sub) ?_
  refine le_csInf ⟨G q₀, hGK_sub (Set.mem_image_of_mem G hq₀K)⟩ ?_
  rintro _ ⟨s0, s1, s2, w0, w1, hs0, hs1, hs2, hsum, rfl⟩
  by_cases hlow : threeStageObjective φ_in x v s0 s1 s2 w0 w1 ≤ M' + ‖v‖ ^ 2 / 2 + 1
  · obtain ⟨hw0, hw1⟩ := norm_vel_le_of_threeStageObjective_le hφ' hs0 hs1 hs2 hlow
    let q : (ℝ × ℝ × ℝ) × E × E := ((s0 / T, s1 / T, s2 / T), w0, w1)
    have hqK : q ∈ K := by
      refine ⟨?_, ?_, ?_⟩
      · rw [unitSimplex3]
        refine ⟨⟨⟨div_nonneg hs0 hT.le, (div_le_one hT).mpr (by linarith)⟩,
          ⟨div_nonneg hs1 hT.le, (div_le_one hT).mpr (by linarith)⟩,
          ⟨div_nonneg hs2 hT.le, (div_le_one hT).mpr (by linarith)⟩⟩, ?_⟩
        change s0 / T + s1 / T + s2 / T ≤ 1
        calc
          s0 / T + s1 / T + s2 / T = (s0 + s1 + s2) / T := by ring
          _ ≤ 1 := (div_le_one hT).mpr hsum
      · simp [q, Metric.mem_closedBall, dist_zero_right, hw0.trans hR_mono]
      · simp [q, Metric.mem_closedBall, dist_zero_right, hw1.trans hR_mono]
    have hGq_eq : G q = threeStageObjective φ_in x v s0 s1 s2 w0 w1 := by
      dsimp only [G, q]
      rw [mul_div_cancel₀ s0 hT.ne', mul_div_cancel₀ s1 hT.ne', mul_div_cancel₀ s2 hT.ne']
    exact (csInf_le hGK_bdd (Set.mem_image_of_mem G hqK)).trans_eq hGq_eq
  · exact (csInf_le hGK_bdd (Set.mem_image_of_mem G hq₀K)).trans (hGq₀_le.trans (by linarith))

/-- At `T = 0`, the simplex objective infimum equals `(⨅ w : E, φ_in x w) + ‖v‖ ^ 2 / 2`. -/
public theorem sInf_unitSimplex3_zero_time {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ_in : E → E → ℝ} {M V : ℝ}
    (hφ : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M)
    (x : E) (v : E) (_hV : 0 ≤ V) :
    let R := Real.sqrt (4 * max M 0 + V ^ 2 + 2)
    let K : Set ((ℝ × ℝ × ℝ) × E × E) :=
      unitSimplex3 ×ˢ Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R
    let G0 : ((ℝ × ℝ × ℝ) × E × E) → ℝ := fun q ↦
      threeStageObjective φ_in x v (0 * q.1.1) (0 * q.1.2.1) (0 * q.1.2.2) q.2.1 q.2.2
    sInf (G0 '' K) = (⨅ w : E, φ_in x w) + ‖v‖ ^ 2 / 2 := by
  intro R K G0
  let M' := max M 0
  have hM' : 0 ≤ M' := le_max_right M 0
  have hφ' : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M' :=
    fun z w ↦ (hφ z w).trans (le_max_left M 0)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hbdd_phi : BddBelow (Set.range (φ_in x)) := by
    refine ⟨-M', ?_⟩
    rintro _ ⟨w, rfl⟩
    have h0 := (abs_le.mp (hφ' x w)).1
    linarith [sq_nonneg ‖w‖]
  let q₀ : (ℝ × ℝ × ℝ) × E × E := (((0 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : E), (0 : E))
  have hq₀K : q₀ ∈ K := ⟨zero_mem_unitSimplex3, by simp [q₀, hR_nn], by simp [q₀, hR_nn]⟩
  have hG0_simp : ∀ q, G0 q = φ_in x q.2.1 + ‖q.2.2‖ ^ 2 / 2 + ‖v‖ ^ 2 / 2 := by
    intro q
    dsimp only [G0, threeStageObjective]
    simp
  have hG0_bdd : BddBelow (G0 '' K) := by
    refine ⟨(⨅ w : E, φ_in x w) + ‖v‖ ^ 2 / 2, ?_⟩
    rintro _ ⟨q, _, rfl⟩
    rw [hG0_simp]
    have hle := ciInf_le hbdd_phi q.2.1
    linarith [sq_nonneg ‖q.2.2‖]
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    refine le_ciInf fun w ↦ ?_
    rw [sub_le_iff_le_add]
    by_cases hw_low : φ_in x w ≤ M' + 1
    · have hw_norm : ‖w‖ ≤ R := by
        have h0 := (abs_le.mp (hφ' x w)).1
        rw [← Real.sqrt_sq (norm_nonneg w)]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg V])
      let qw : (ℝ × ℝ × ℝ) × E × E := (((0 : ℝ), (0 : ℝ), (0 : ℝ)), w, (0 : E))
      have hqwK : qw ∈ K := by
        refine ⟨zero_mem_unitSimplex3, ?_, ?_⟩
        · simp [qw, Metric.mem_closedBall, dist_zero_right, hw_norm]
        · simp [qw, hR_nn]
      refine (csInf_le hG0_bdd (Set.mem_image_of_mem G0 hqwK)).trans_eq ?_
      rw [hG0_simp]
      simp [qw]
    · have h0_hi : φ_in x 0 ≤ M' := by
        have h0 := (abs_le.mp (hφ' x 0)).2
        rw [norm_zero] at h0
        linarith
      refine (csInf_le hG0_bdd (Set.mem_image_of_mem G0 hq₀K)).trans ?_
      rw [hG0_simp]
      dsimp only [q₀]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        add_zero]
      linarith
  · refine le_csInf ⟨G0 q₀, Set.mem_image_of_mem G0 hq₀K⟩ ?_
    rintro _ ⟨q, _, rfl⟩
    rw [hG0_simp]
    have hle := ciInf_le hbdd_phi q.2.1
    linarith [sq_nonneg ‖q.2.2‖]

/-- Two-stage minimizer attainment at terminal velocity `0` on finite-dimensional `E`, with strict
duration slack `s0 + s1 < T` whenever `0` is the unique velocity minimizer of `seqHopfLax`. -/
public theorem exists_twoStage_min_zero_vel {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {φ_in : E → E → ℝ} (hcont : Continuous (Function.uncurry φ_in))
    {M T : ℝ} (hφ : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M)
    (hT : 0 < T) (x₀ : E) :
    ∃ (s0 s1 : ℝ) (w0 w1 : E),
      0 ≤ s0 ∧ 0 ≤ s1 ∧ s0 + s1 ≤ T ∧
      seqHopfLax φ_in T x₀ 0 = φ_in (x₀ - (s0 • w0 + s1 • w1)) w0 + ‖w1‖ ^ 2 / 2 + s0 + s1 ∧
      (∀ T' : ℝ, 0 < T' → s0 + s1 ≤ T' → seqHopfLax φ_in T' x₀ 0 ≤ seqHopfLax φ_in T x₀ 0) ∧
      ((∀ w : E, seqHopfLax φ_in T x₀ w = seqHopfLax φ_in T x₀ 0 → w = 0) → s0 + s1 < T) := by
  let R := Real.sqrt (4 * max M 0 + (0 : ℝ) ^ 2 + 2)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  let K : Set ((ℝ × ℝ × ℝ) × E × E) :=
    unitSimplex3 ×ˢ Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R
  have hK_comp : IsCompact K :=
    isCompact_unitSimplex3.prod
      ((isCompact_closedBall (0 : E) R).prod (isCompact_closedBall (0 : E) R))
  let q₀ : (ℝ × ℝ × ℝ) × E × E := (((0 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : E), (0 : E))
  have hq₀K : q₀ ∈ K := ⟨zero_mem_unitSimplex3, by simp [q₀, hR_nn], by simp [q₀, hR_nn]⟩
  let G : ((ℝ × ℝ × ℝ) × E × E) → ℝ := fun q ↦
    threeStageObjective φ_in x₀ 0 (T * q.1.1) (T * q.1.2.1) (T * q.1.2.2) q.2.1 q.2.2
  have hG_cont : Continuous G := by
    dsimp only [G, threeStageObjective]
    have hc_a0 : Continuous (fun q : (ℝ × ℝ × ℝ) × E × E ↦ T * q.1.1) :=
      continuous_const.mul (continuous_fst.comp continuous_fst)
    have hc_a1 : Continuous (fun q : (ℝ × ℝ × ℝ) × E × E ↦ T * q.1.2.1) :=
      continuous_const.mul (continuous_fst.comp (continuous_snd.comp continuous_fst))
    have hc_a2 : Continuous (fun q : (ℝ × ℝ × ℝ) × E × E ↦ T * q.1.2.2) :=
      continuous_const.mul (continuous_snd.comp (continuous_snd.comp continuous_fst))
    have hc_w0 : Continuous (fun q : (ℝ × ℝ × ℝ) × E × E ↦ q.2.1) :=
      continuous_fst.comp continuous_snd
    have hc_w1 : Continuous (fun q : (ℝ × ℝ × ℝ) × E × E ↦ q.2.2) :=
      continuous_snd.comp continuous_snd
    have hc_pos : Continuous (fun q : (ℝ × ℝ × ℝ) × E × E ↦
        x₀ - ((T * q.1.1) • q.2.1 + (T * q.1.2.1) • q.2.2 + (T * q.1.2.2) • (0 : E))) :=
      continuous_const.sub (((hc_a0.smul hc_w0).add (hc_a1.smul hc_w1)).add
        (hc_a2.smul continuous_const))
    have hc_phi : Continuous (fun q : (ℝ × ℝ × ℝ) × E × E ↦
        φ_in (x₀ - ((T * q.1.1) • q.2.1 + (T * q.1.2.1) • q.2.2 + (T * q.1.2.2) • (0 : E)))
          q.2.1) :=
      hcont.comp (hc_pos.prodMk hc_w0)
    exact (((((hc_phi.add (((continuous_norm.comp hc_w1).pow 2).div_const 2)).add
      continuous_const).add hc_a0).add hc_a1).add hc_a2)
  obtain ⟨⟨⟨a0, a1, a2⟩, w0, w1⟩, hq_mem, hq_min⟩ :=
    hK_comp.exists_isMinOn ⟨q₀, hq₀K⟩ hG_cont.continuousOn
  have ha_simp : (a0, a1, a2) ∈ unitSimplex3 := hq_mem.1
  rw [unitSimplex3] at ha_simp
  rcases ha_simp with ⟨⟨⟨ha0, _⟩, ⟨ha1, _⟩, ⟨ha2, _⟩⟩, hsum_a⟩
  dsimp only at ha0 ha1 ha2 hsum_a
  let s0 := T * a0
  let s1 := T * a1
  let s2 := T * a2
  have hs0 : 0 ≤ s0 := mul_nonneg hT.le ha0
  have hs1 : 0 ≤ s1 := mul_nonneg hT.le ha1
  have hs2 : 0 ≤ s2 := mul_nonneg hT.le ha2
  have hsum_all : s0 + s1 + s2 ≤ T := by
    calc
      s0 + s1 + s2 = T * (a0 + a1 + a2) := by ring
      _ ≤ T * 1 := mul_le_mul_of_nonneg_left hsum_a hT.le
      _ = T := mul_one T
  have hs01_le : s0 + s1 ≤ T := by linarith
  have hsInf_GK : sInf (G '' K) = G ((a0, a1, a2), w0, w1) := by
    have hbdd : BddBelow (G '' K) := by
      refine ⟨G ((a0, a1, a2), w0, w1), ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      exact hq_min hq
    exact le_antisymm
      (csInf_le hbdd (Set.mem_image_of_mem G hq_mem))
      (le_csInf ⟨_, Set.mem_image_of_mem G hq_mem⟩ (by
        rintro _ ⟨q, hq, rfl⟩
        exact hq_min hq))
  have hu_eq_GK : seqHopfLax φ_in T x₀ 0 = G ((a0, a1, a2), w0, w1) := by
    rw [seqHopfLax_eq_min_free_and_threeStage hcont hφ hT x₀ 0,
      sInf_threeStage_eq_sInf_unitSimplex3 hφ hT x₀ (v := (0 : E)) (V := 0) (by simp) le_rfl]
    change min _ (sInf (G '' K)) = G ((a0, a1, a2), w0, w1)
    rw [hsInf_GK, min_eq_right_iff]
    have hle0 : G ((a0, a1, a2), w0, w1) ≤ G q₀ := hq_min hq₀K
    have hGq₀ : G q₀ = φ_in x₀ 0 := by
      dsimp only [G, q₀, threeStageObjective]
      simp
    rw [hGq₀] at hle0
    rw [smul_zero, sub_zero]
    linarith
  have hu_val :
      seqHopfLax φ_in T x₀ 0 = φ_in (x₀ - (s0 • w0 + s1 • w1)) w0 + ‖w1‖ ^ 2 / 2 + s0 + s1 := by
    have hle_up :
        seqHopfLax φ_in T x₀ 0 ≤
          φ_in (x₀ - (s0 • w0 + s1 • w1)) w0 + ‖w1‖ ^ 2 / 2 + s0 + s1 := by
      have h3 := seqHopfLax_le_threeStageObjective hcont hφ hT hs0 hs1 le_rfl
        (by linarith : s0 + s1 + 0 ≤ T) x₀ 0 w0 w1
      rw [threeStageObjective] at h3
      simp only [smul_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div] at h3
      exact h3
    have hle_dn :
        φ_in (x₀ - (s0 • w0 + s1 • w1)) w0 + ‖w1‖ ^ 2 / 2 + s0 + s1 ≤
          seqHopfLax φ_in T x₀ 0 := by
      rw [hu_eq_GK]
      dsimp only [G, threeStageObjective, s0, s1, s2] at *
      simp only [smul_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div]
      linarith
    exact le_antisymm hle_up hle_dn
  refine ⟨s0, s1, w0, w1, hs0, hs1, hs01_le, hu_val, ?_, ?_⟩
  · intro T' hT' hs_T'
    have h3 := seqHopfLax_le_threeStageObjective hcont hφ hT' hs0 hs1 le_rfl
      (by linarith : s0 + s1 + 0 ≤ T') x₀ 0 w0 w1
    rw [threeStageObjective] at h3
    simp only [smul_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div] at h3
    exact h3.trans_eq hu_val.symm
  · intro huniq
    by_contra hnot_lt
    have hs_eq : s0 + s1 = T := le_antisymm hs01_le (not_lt.mp hnot_lt)
    rcases eq_or_lt_of_le hs1 with hs1_z | hs1_pos
    · have hs0_T : s0 = T := by linarith
      have hw0_ne : w0 ≠ 0 := by
        intro hw0_z
        have h0_le : seqHopfLax φ_in T x₀ 0 ≤ φ_in x₀ 0 := by
          have h3 := seqHopfLax_le_threeStageObjective hcont hφ hT le_rfl le_rfl le_rfl
            (by linarith : (0 : ℝ) + 0 + 0 ≤ T) x₀ 0 0 0
          rw [threeStageObjective] at h3
          simpa using h3
        have hval_z := hu_val
        rw [hw0_z, hs0_T, ← hs1_z] at hval_z
        simp only [smul_zero, zero_smul, add_zero, sub_zero] at hval_z
        linarith [sq_nonneg ‖w1‖]
      have hle_w0 : seqHopfLax φ_in T x₀ w0 ≤ seqHopfLax φ_in T x₀ 0 := by
        have hstep := seqHopfLax_le_free_step hφ le_rfl hT.le x₀ w0
        rw [zero_add, seqHopfLax_zero] at hstep
        have hval_T := hu_val
        rw [hs0_T, ← hs1_z, zero_smul, add_zero, add_zero] at hval_T
        have htr_le : (if ‖w0‖ ≠ 0 then (1 : ℝ) else 0) * T ≤ T := by
          split_ifs
          · linarith
          · linarith
        linarith [sq_nonneg ‖w1‖]
      have heq_w0 : seqHopfLax φ_in T x₀ w0 = seqHopfLax φ_in T x₀ 0 :=
        le_antisymm hle_w0 (seqHopfLax_zero_vel_le hφ hT x₀ w0)
      exact hw0_ne (huniq w0 heq_w0)
    · have hw1_ne : w1 ≠ 0 := by
        intro hw1_z
        have h3 := seqHopfLax_le_threeStageObjective hcont hφ hT hs0 le_rfl le_rfl
          (by linarith : s0 + 0 + 0 ≤ T) x₀ 0 w0 0
        rw [threeStageObjective] at h3
        simp only [smul_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_div] at h3
        have hval_z := hu_val
        rw [hw1_z, smul_zero, add_zero, norm_zero] at hval_z
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
          add_zero] at hval_z
        linarith
      have hle_w1 : seqHopfLax φ_in T x₀ w1 ≤ seqHopfLax φ_in T x₀ 0 := by
        have h3 := seqHopfLax_le_threeStageObjective hcont hφ hT hs0 le_rfl hs1
          (by linarith : s0 + 0 + s1 ≤ T) x₀ w1 w0 0
        rw [threeStageObjective] at h3
        simp only [zero_smul, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_div] at h3
        linarith [hu_val]
      have heq_w1 : seqHopfLax φ_in T x₀ w1 = seqHopfLax φ_in T x₀ 0 :=
        le_antisymm hle_w1 (seqHopfLax_zero_vel_le hφ hT x₀ w1)
      exact hw1_ne (huniq w1 heq_w1)

end PDE

end
