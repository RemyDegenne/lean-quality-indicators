module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorraine A. K Ayad, Giulia Bernardini,
   Roberto Grossi, Costas S. Iliopoulos, Nadia Pisanti, Solon P. Pissis, Giovanna Rosone,
   "Longest Property-Preserved Common Factor", arXiv:1810.02099,
   https://arxiv.org/abs/1810.02099. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_02099.WordRAM.RMQBlock

import CslibFrontier.Tactic.Realize
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith


/-!
# RMQ Lookup Tables, Micro-Tables, and Sparse Table Builders

Table-construction subprograms for the Fischer–Heun (2006) RMQ preprocessing:
- `rmqFillLogProg`: fills `floorLog[1..M]`.
- `rmqFillPowProg`: fills `pow2[0..K)`.
- `rmqFillMicroProg`: lazily fills one block signature's `b × b` micro-table.
- `rmqSparseTableProg`: fills levels `1..K-1` of the block-minima sparse table.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write


/-- One step of `rmqFillLogProg`: sets `logBase[i] = logBase[i / 2] + 1`. -/
private def rmqFillLogStep (d : ℕ × ℕ) : Memory.Prog ℕ := do
  let prev ← Memory.read (d.1 + d.2 / 2)
  Memory.write (d.1 + d.2) (prev + 1)
  pure (d.2 + 1)

private theorem rmqFillLogStep_realizes :
    Realizes .exact rmqFillLogStep (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => Fits w (d.1 + d.2) ∧ Fits w (s.mem (d.1 + d.2 / 2) + 1) ∧ Fits w (d.2 + 1) ∧
        Fits w 2)
      (fun _ _ => 0) := by
  unfold rmqFillLogStep; realize
  all_goals
    first
    | decide
    | exact h.1.of_le (by omega)
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2

/-- Fills `mem[logBase + i] = Nat.log 2 i` for all `0 ≤ i ≤ M` (`1 ≤ M`). -/
def rmqFillLogProg (d : ℕ × ℕ) : Memory.Prog Unit := do
  let logBase := d.1
  let M := d.2
  Memory.write logBase 0
  Memory.write (logBase + 1) 0
  let _ ← iterate rmqFillLogStep logBase (M - 1) 2
  pure ()

/-- Specification of `rmqFillLogProg`. -/
theorem rmqFillLogProg_spec {logBase M : ℕ} (hM : 1 ≤ M) (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (rmqFillLogProg (logBase, M))
    (∀ i, 1 ≤ i → i ≤ M → s'.mem (logBase + i) = Nat.log 2 i) ∧
    (∀ addr, (addr < logBase ∨ logBase + M + 1 ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost (rmqFillLogProg (logBase, M)) s ≤ 2 * M + 2 := by
  set s0 : Memory.State := (Memory.spec 0).clientState s (Memory.write logBase 0)
  set s1 : Memory.State := (Memory.spec 0).clientState s0 (Memory.write (logBase + 1) 0)
  have hinv := iterate_invariant_of rmqFillLogStep logBase
    (fun rem (i : ℕ) t => i + rem = M + 1 ∧ 2 ≤ i ∧
      (∀ k, 1 ≤ k → k < i → t.mem (logBase + k) = Nat.log 2 k) ∧
      (∀ addr, (addr < logBase ∨ logBase + M + 1 ≤ addr) → t.mem addr = s.mem addr) ∧
      t.frontier = s.frontier)
    (fun rem i t ⟨hsum, hi2, hlog, hpres, hfr⟩ => by
      have hdiv_ge : 1 ≤ i / 2 := by omega
      have hdiv_lt : i / 2 < i := by omega
      have hprev := hlog (i / 2) hdiv_ge hdiv_lt
      have hlog_eq : Nat.log 2 (i / 2) + 1 = Nat.log 2 i :=
        (Nat.log_of_one_lt_of_le (by decide) (by omega)).symm
      unfold rmqFillLogStep
      rw [clientResult_bind_read, clientResult_bind_write, clientResult_pure,
        clientState_bind_read, clientState_bind_write, clientState_pure, hprev, hlog_eq]
      refine ⟨by omega, by omega, fun k hk1 hki => ?_, fun addr haddr => ?_, hfr⟩
      · dsimp only
        rcases eq_or_ne k i with rfl | hne
        · rw [Function.update_self]
        · rw [Function.update_of_ne (by omega)]; exact hlog k hk1 (by omega)
      · dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr haddr)
    (n := M - 1) (a := 2) (s := s1)
    ⟨by omega, le_rfl, fun k hk1 hk2 => by
      obtain rfl : k = 1 := by omega
      dsimp only [s1, s0]; rw [clientState_write, clientState_write]; simp,
      fun addr haddr => by
        dsimp only [s1, s0]; rw [clientState_write, clientState_write]
        dsimp only; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)],
      by dsimp only [s1, s0]; rw [clientState_write, clientState_write]⟩
  have hcost_loop : memoryCost (iterate rmqFillLogStep logBase (M - 1) 2) s1 ≤ 2 * (M - 1) :=
    memoryCost_iterate_le_of rmqFillLogStep 2 logBase (fun _ _ => by
      unfold rmqFillLogStep
      exact memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ => by simp)
      (M - 1) 2 s1
  dsimp only; unfold rmqFillLogProg
  rw [clientState_bind, clientState_bind, clientState_bind, clientState_pure]
  refine ⟨fun i hi1 hiM => hinv.2.2.1 i hi1 (by have := hinv.1; omega),
    hinv.2.2.2.1, hinv.2.2.2.2, ?_⟩
  rw [memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
    memoryCost_bind', memoryCost_pure]
  dsimp only [s1, s0] at hcost_loop ⊢
  omega

/-- Exact Word-RAM realization of `rmqFillLogProg`. -/
theorem rmqFillLogProg_realizes :
    Realizes .exact rmqFillLogProg (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => 1 ≤ d.2 ∧ Fits w (d.1 + d.2 + 1)) (fun _ _ => 0) := by
  unfold rmqFillLogProg
  realize [rmqFillLogStep_realizes]
  all_goals
    obtain ⟨hM, hfl⟩ := h
    try exact hfl.of_le (by omega)
    try omega
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (i : ℕ) t => i + rem = d.2 + 1 ∧ 2 ≤ i ∧
        ∀ k, 1 ≤ k → k < i → t.mem (d.1 + k) ≤ k) ?_ ?_
    · intro rem i t ⟨hsum, hi2, hbd⟩
      dsimp only
      have hprev := hbd (i / 2) (by omega) (by omega)
      refine ⟨⟨hfl.of_le (by omega), hfl.of_le (by omega), hfl.of_le (by omega),
        hfl.of_le (by omega)⟩, ?_⟩
      unfold rmqFillLogStep
      rw [clientResult_bind_read, clientResult_bind_write, clientResult_pure,
        clientState_bind_read, clientState_bind_write, clientState_pure]
      refine ⟨by omega, by omega, fun k hk1 hki => ?_⟩
      dsimp only
      rcases eq_or_ne k i with rfl | hne
      · rw [Function.update_self]; omega
      · rw [Function.update_of_ne (by omega)]; exact hbd k hk1 (by omega)
    · refine ⟨by omega, le_rfl, fun k hk1 hk2 => ?_⟩
      obtain rfl : k = 1 := by omega
      simp only [Function.update_self]; exact Nat.zero_le _

/-- Admissibility of `rmqFillLogProg`. -/
theorem validHistory_rmqFillLogProg {w logBase M : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hM : 1 ≤ M) (hfr : logBase + M + 1 ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (rmqFillLogProg (logBase, M))) := by
  unfold rmqFillLogProg; dsimp only
  refine validHistory_write_bind (by omega) (fits_zero w) ?_
  refine validHistory_write_bind (by dsimp only; omega) (fits_zero w) ?_
  set s1 : Memory.State :=
    ⟨Function.update (Function.update s.mem logBase 0) (logBase + 1) 0, s.frontier⟩
  have haux : ∀ m (i : ℕ) (t : Memory.State), i + m = M + 1 → 2 ≤ i →
      t.frontier = s.frontier → (∀ k, 1 ≤ k → k < i → t.mem (logBase + k) ≤ k) →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate rmqFillLogStep logBase m i)) := by
    intro m; induction m with
    | zero => intro _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ m ih =>
      intro i t hsum hi2 hfrt hbd
      have hprev := hbd (i / 2) (by omega) (by omega)
      have hv : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (rmqFillLogStep (logBase, i))) := by
        unfold rmqFillLogStep; dsimp only
        exact validHistory_read_bind (by omega) (validHistory_write_bind (by omega)
          (hwf.frontier_fits.of_le (by omega)) (validHistory_pure _ _ _))
      refine validHistory_bind_step hv ?_
      unfold rmqFillLogStep
      rw [clientResult_bind_read, clientResult_bind_write, clientResult_pure,
        clientState_bind_read, clientState_bind_write, clientState_pure]
      refine ih (i + 1) _ (by omega) (by omega) hfrt fun k hk1 hki => ?_
      dsimp only
      rcases eq_or_ne k i with rfl | hne
      · rw [Function.update_self]; omega
      · rw [Function.update_of_ne (by omega)]; exact hbd k hk1 (by omega)
  refine validHistory_bind_step (haux (M - 1) 2 s1 (by omega) le_rfl rfl (fun k hk1 hk2 => by
    obtain rfl : k = 1 := (by omega)
    simp [s1])) (validHistory_pure _ _ _)

/-- One step of `rmqFillPowProg`: writes `powBase[i] = p` and doubles `p`. -/
private def rmqFillPowStep (d : ℕ × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  Memory.write (d.1 + d.2.1) d.2.2
  pure (d.2.1 + 1, d.2.2 + d.2.2)

private theorem rmqFillPowStep_realizes :
    Realizes .exact rmqFillPowStep (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => Fits w (d.1 + d.2.1) ∧ Fits w (d.2.1 + 1) ∧ Fits w (2 * d.2.2))
      (fun _ _ => 0) := by
  unfold rmqFillPowStep; realize
  all_goals
    first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.of_le (by omega)

/-- Fills `mem[powBase + k] = 2 ^ k` for all `0 ≤ k < K`. -/
def rmqFillPowProg (d : ℕ × ℕ) : Memory.Prog Unit := do
  let _ ← iterate rmqFillPowStep d.1 d.2 (0, 1)
  pure ()

/-- Specification of `rmqFillPowProg`. -/
theorem rmqFillPowProg_spec (powBase K : ℕ) (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (rmqFillPowProg (powBase, K))
    (∀ k < K, s'.mem (powBase + k) = 2 ^ k) ∧
    (∀ addr, (addr < powBase ∨ powBase + K ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost (rmqFillPowProg (powBase, K)) s ≤ K := by
  have hinv := iterate_invariant_of rmqFillPowStep powBase
    (fun rem (st : ℕ × ℕ) t => st.1 + rem = K ∧ st.2 = 2 ^ st.1 ∧
      (∀ k < st.1, t.mem (powBase + k) = 2 ^ k) ∧
      (∀ addr, (addr < powBase ∨ powBase + K ≤ addr) → t.mem addr = s.mem addr) ∧
      t.frontier = s.frontier)
    (fun rem st t ⟨hsum, hp, hdone, hpres, hfr⟩ => by
      rcases st with ⟨i, p⟩; dsimp only at hsum hp hdone ⊢
      unfold rmqFillPowStep
      rw [clientResult_bind_write, clientResult_pure, clientState_bind_write, clientState_pure]
      dsimp only
      refine ⟨by omega, by rw [hp, Nat.pow_succ]; omega, fun k hk => ?_,
        fun addr haddr => ?_, hfr⟩
      · rcases eq_or_ne k i with rfl | hne
        · rw [Function.update_self, hp]
        · rw [Function.update_of_ne (by omega)]; exact hdone k (by omega)
      · rw [Function.update_of_ne (by omega)]; exact hpres addr haddr)
    (n := K) (a := (0, 1)) (s := s)
    ⟨Nat.zero_add _, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, rfl⟩
  have hcost : memoryCost (iterate rmqFillPowStep powBase K (0, 1)) s ≤ K :=
    (memoryCost_iterate_le_of rmqFillPowStep 1 powBase (fun _ _ => by
      unfold rmqFillPowStep; exact memoryCost_write_bind_le fun _ _ => by simp) K (0, 1) s).trans
      (by omega)
  dsimp only; unfold rmqFillPowProg
  rw [clientState_bind, clientState_pure]
  refine ⟨fun k hk => hinv.2.2.1 k (by have := hinv.1; omega),
    hinv.2.2.2.1, hinv.2.2.2.2, ?_⟩
  rw [memoryCost_bind', memoryCost_pure]; omega

/-- Exact Word-RAM realization of `rmqFillPowProg`. -/
theorem rmqFillPowProg_realizes :
    Realizes .exact rmqFillPowProg (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => Fits w (d.1 + d.2) ∧ Fits w (2 ^ d.2)) (fun _ _ => 0) := by
  unfold rmqFillPowProg
  realize [rmqFillPowStep_realizes]
  · exact h.2.of_le (Nat.one_le_two_pow)
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (st : ℕ × ℕ) _ => st.1 + rem = d.2 ∧ st.2 = 2 ^ st.1) ?_ ?_
    · intro rem st t ⟨hsum, hp⟩
      dsimp only
      have hpow_le : 2 * st.2 ≤ 2 ^ d.2 := by
        rw [hp, ← Nat.mul_comm (2 ^ st.1), ← Nat.pow_succ]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      refine ⟨⟨h.1.of_le (by omega), h.1.of_le (by omega), h.2.of_le hpow_le⟩, ?_⟩
      unfold rmqFillPowStep; rw [clientResult_bind_write, clientResult_pure]; dsimp only
      exact ⟨by omega, by rw [hp, Nat.pow_succ]; omega⟩
    · exact ⟨Nat.zero_add _, rfl⟩

/-- Admissibility of `rmqFillPowProg`. -/
theorem validHistory_rmqFillPowProg {w powBase K : ℕ} {s : Memory.State}
    (hfr : powBase + K ≤ s.frontier) (hfp : Fits w (2 ^ K)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (rmqFillPowProg (powBase, K))) := by
  unfold rmqFillPowProg
  have haux : ∀ m (st : ℕ × ℕ) (t : Memory.State), st.1 + m = K → st.2 = 2 ^ st.1 →
      t.frontier = s.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate rmqFillPowStep powBase m st)) := by
    intro m; induction m with
    | zero => intro _ _ _ _ _; exact validHistory_pure _ _ _
    | succ m ih =>
      intro st t hsum hp hfrt
      have hp_le : st.2 ≤ 2 ^ K := hp ▸ Nat.pow_le_pow_right (by decide) (by omega)
      have hv : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (rmqFillPowStep (powBase, st))) := by
        unfold rmqFillPowStep; dsimp only
        exact validHistory_write_bind (by omega) (hfp.of_le hp_le) (validHistory_pure _ _ _)
      refine validHistory_bind_step hv ?_
      unfold rmqFillPowStep
      rw [clientResult_bind_write, clientResult_pure, clientState_bind_write, clientState_pure]
      dsimp only
      exact ih _ _ (by omega) (by rw [hp, Nat.pow_succ]; omega) hfrt
  exact validHistory_bind_step (haux K (0, 1) s (Nat.zero_add _) rfl rfl) (validHistory_pure _ _ _)


/-! ## Phase 3: Lazy in-block micro-table builder (`rmqFillMicroProg`) -/

/-- Inner DP step for `rmqFillMicroProg`: extends argmin from `[i, j - 1]` to `[i, j]` and
stores it at `rowBase + j`. -/
private def rmqMicroInnerStep (d : (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let arrBase := d.1.1
  let n := d.1.2.1
  let blkStart := d.1.2.2.1
  let rowBase := d.1.2.2.2.1
  let j := d.2.1
  let best := d.2.2
  let _ ← Memory.read arrBase
  if blkStart + j < n then
    let vj ← Memory.read (arrBase + (blkStart + j))
    let vb ← Memory.read (arrBase + (blkStart + best))
    let best' := if vj < vb then j else best
    Memory.write (rowBase + j) best'
    pure (j + 1, best')
  else
    Memory.write (rowBase + j) best
    pure (j + 1, best)

private theorem rmqMicroInnerStep_realizes :
    Realizes .exact rmqMicroInnerStep
      (WordEncoding.encode (α := (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let arrBase := d.1.1; let n := d.1.2.1; let blkStart := d.1.2.2.1
        let rowBase := d.1.2.2.2.1; let b := d.1.2.2.2.2
        let j := d.2.1; let best := d.2.2
        j < b ∧ best < j ∧
        Fits w (arrBase + n) ∧ Fits w (blkStart + b) ∧ Fits w (rowBase + b))
      (fun _ _ => 0) := by
  unfold rmqMicroInnerStep; realize
  all_goals
    obtain ⟨hjb, hbj, hfa, hfbs, hfr⟩ := h
    first
    | exact hfa.of_le (by omega)
    | exact hfbs.of_le (by omega)
    | exact hfr.of_le (by omega)

/-- Outer row step for `rmqFillMicroProg`: fills `sigBase[i * b + j]` for all `i ≤ j < b`. -/
private def rmqMicroOuterStep (d : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let arrBase := d.1.1
  let n := d.1.2.1
  let b := d.1.2.2.1
  let blkStart := d.1.2.2.2.1
  let sigBase := d.1.2.2.2.2
  let i := d.2
  let rowBase := sigBase + i * b
  Memory.write (rowBase + i) i
  let _ ← iterate rmqMicroInnerStep (arrBase, n, blkStart, rowBase, b) (b - 1 - i) (i + 1, i)
  pure (i + 1)

/-- Fills the `b × b` upper-triangular micro-table at `sigBase = microTblBase + sig * (b * b)`
using the block `blk` (`blkStart = blk * b`). -/
def rmqFillMicroProg (d : ℕ × ℕ × ℕ × ℕ × ℕ) : Memory.Prog Unit := do
  let _ ← iterate rmqMicroOuterStep d d.2.2.1 0
  pure ()

/-- Specification of `rmqFillMicroProg`. -/
theorem rmqFillMicroProg_spec {arrBase n b blk sigBase : ℕ} {s : Memory.State}
    (hdisj : arrBase + n ≤ sigBase ∨ sigBase + b * b ≤ arrBase) :
    let prog := rmqFillMicroProg (arrBase, n, b, blk * b, sigBase)
    let s' := (Memory.spec 0).clientState s prog
    (∀ i j, i ≤ j → j < b →
      IsBlockArgmin (blockVal (fun t => s.mem (arrBase + t)) n b blk) i j
        (s'.mem (sigBase + i * b + j))) ∧
    (∀ addr, (addr < sigBase ∨ sigBase + b * b ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 4 * (b * b) := by
  set f := fun t => s.mem (arrBase + t)
  have hrow : ∀ (i : ℕ) (hi : i < b) (t : Memory.State),
      (∀ addr, (addr < sigBase ∨ sigBase + b * b ≤ addr) → t.mem addr = s.mem addr) →
      let t' := (Memory.spec 0).clientState t
        (rmqMicroOuterStep ((arrBase, n, b, blk * b, sigBase), i))
      (Memory.spec 0).clientResult t
        (rmqMicroOuterStep ((arrBase, n, b, blk * b, sigBase), i)) = i + 1 ∧
      (∀ j, i ≤ j → j < b → IsBlockArgmin (blockVal f n b blk) i j (t'.mem (sigBase + i * b + j))) ∧
      (∀ addr, (addr < sigBase + i * b ∨ sigBase + i * b + b ≤ addr) → t'.mem addr = t.mem addr) ∧
      t'.frontier = t.frontier ∧
      memoryCost (rmqMicroOuterStep ((arrBase, n, b, blk * b, sigBase), i)) t ≤ 4 * b := by
    intro i hi t hpres
    have ht_arr : ∀ k < n, t.mem (arrBase + k) = f k := fun k hk =>
      hpres _ (by rcases hdisj with h | h <;> omega)
    have hrow_hi : sigBase + i * b + b ≤ sigBase + b * b := by
      have : (i + 1) * b ≤ b * b := Nat.mul_le_mul_right b hi
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    set t0 : Memory.State := ⟨Function.update t.mem (sigBase + i * b + i) i, t.frontier⟩
    have hinner := iterate_invariant_of rmqMicroInnerStep
      (arrBase, n, blk * b, sigBase + i * b, b)
      (fun rem (st : ℕ × ℕ) u => st.1 + rem = b ∧ i < st.1 ∧
        IsBlockArgmin (blockVal f n b blk) i (st.1 - 1) st.2 ∧
        (∀ j, i ≤ j → j < st.1 →
          IsBlockArgmin (blockVal f n b blk) i j (u.mem (sigBase + i * b + j))) ∧
        (∀ addr, (addr < sigBase + i * b ∨ sigBase + i * b + b ≤ addr) →
          u.mem addr = t.mem addr) ∧
        u.frontier = t.frontier)
      (fun rem st u ⟨hsum, hi_lt, hbest, hdone, hpu, hfr⟩ => by
        rcases st with ⟨j, best⟩; dsimp only at hsum hi_lt hbest hdone ⊢
        have hu_arr : ∀ k < n, u.mem (arrBase + k) = f k := fun k hk =>
          (hpu _ (by rcases hdisj with h | h <;> omega)).trans (ht_arr k hk)
        have hbest_eq : j = (j - 1) + 1 := by omega
        have hext := isBlockArgmin_extend (f := f) (n := n) (b := b) (blk := blk) (i := i)
          (j := j - 1) (best := best) hbest
        rw [← hbest_eq] at hext
        have hbest_lt : best < j := by have := hbest.2.1; omega
        unfold rmqMicroInnerStep; dsimp only
        rw [clientResult_bind_read, clientState_bind_read]
        by_cases hin : blk * b + j < n
        · have hb_in : blk * b + best < n := by omega
          rw [ite_eq_left hin, clientResult_bind_read, clientState_bind_read,
            clientResult_bind_read, clientState_bind_read, hu_arr _ hin, hu_arr _ hb_in,
            clientResult_bind_write, clientResult_pure, clientState_bind_write, clientState_pure]
          have hbest'_eq : (if f (blk * b + j) < f (blk * b + best) then j else best) =
              (if blk * b + j < n ∧ f (blk * b + j) < f (blk * b + best) then j else best) := by
            simp [hin]
          refine ⟨by omega, by omega, by dsimp only; rwa [Nat.add_sub_cancel, hbest'_eq],
            fun j' hj1 hj2 => ?_, fun addr haddr => ?_, hfr⟩
          · dsimp only
            rcases eq_or_ne j' j with rfl | hne
            · rw [Function.update_self, hbest'_eq]; exact hext
            · rw [Function.update_of_ne (by omega)]; exact hdone j' hj1 (by omega)
          · dsimp only; rw [Function.update_of_ne (by omega)]; exact hpu addr haddr
        · rw [ite_eq_right hin, clientResult_bind_write, clientResult_pure,
            clientState_bind_write, clientState_pure]
          have hbest'_eq : best =
              (if blk * b + j < n ∧ f (blk * b + j) < f (blk * b + best) then j else best) := by
            simp [hin]
          refine ⟨by omega, by omega, by dsimp only; rwa [Nat.add_sub_cancel, hbest'_eq],
            fun j' hj1 hj2 => ?_, fun addr haddr => ?_, hfr⟩
          · dsimp only
            rcases eq_or_ne j' j with rfl | hne
            · rw [Function.update_self, hbest'_eq]; exact hext
            · rw [Function.update_of_ne (by omega)]; exact hdone j' hj1 (by omega)
          · dsimp only; rw [Function.update_of_ne (by omega)]; exact hpu addr haddr)
      (n := b - 1 - i) (a := (i + 1, i)) (s := t0)
      ⟨by omega, Nat.lt_succ_self i,
        ⟨le_rfl, by omega, fun k h1 h2 => (by rw [show k = i by omega]),
          fun k h1 h2 => (by omega)⟩,
        fun j hj1 hj2 => by
          have hji : j = i := by omega
          subst hji
          simp only [t0, Function.update_self]
          exact ⟨le_rfl, le_rfl, fun k h1 h2 => (by rw [show k = j by omega]),
            fun k h1 h2 => (by omega)⟩,
        fun addr haddr => by dsimp only [t0]; exact Function.update_of_ne (by omega) _ _, rfl⟩
    have hcost_in : memoryCost (iterate rmqMicroInnerStep
        (arrBase, n, blk * b, sigBase + i * b, b) (b - 1 - i) (i + 1, i)) t0 ≤ 4 * (b - 1 - i) :=
      memoryCost_iterate_le_of rmqMicroInnerStep 4 _ (fun _ _ => by
        unfold rmqMicroInnerStep
        exact memoryCost_read_bind_le fun _ _ => memoryCost_ite_le
          (memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
            memoryCost_write_bind_le fun _ _ => by simp)
          (memoryCost_write_bind_le fun _ _ => by simp)) (b - 1 - i) (i + 1, i) t0
    dsimp only; unfold rmqMicroOuterStep; dsimp only
    rw [clientResult_bind_write, clientResult_bind, clientResult_pure,
      clientState_bind_write, clientState_bind, clientState_pure]
    refine ⟨rfl, fun j hj1 hjb => hinner.2.2.2.1 j hj1 (by have := hinner.1; omega),
      hinner.2.2.2.2.1, hinner.2.2.2.2.2, ?_⟩
    rw [memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind', memoryCost_pure]
    dsimp only [t0] at hcost_in; omega
  have houter := iterate_invariant_of rmqMicroOuterStep (arrBase, n, b, blk * b, sigBase)
    (fun rem (i : ℕ) t => i + rem = b ∧
      (∀ i' j, i' < i → i' ≤ j → j < b →
        IsBlockArgmin (blockVal f n b blk) i' j (t.mem (sigBase + i' * b + j))) ∧
      (∀ addr, (addr < sigBase ∨ sigBase + b * b ≤ addr) → t.mem addr = s.mem addr) ∧
      t.frontier = s.frontier)
    (fun rem i t ⟨hsum, hdone, hpres, hfr⟩ => by
      have hr := hrow i (by omega) t hpres
      have hi_hi : sigBase + i * b + b ≤ sigBase + b * b := by
        have : (i + 1) * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      rw [hr.1]
      refine ⟨by omega, fun i' j hi' hij hjb => ?_, fun addr haddr => ?_, hr.2.2.2.1.trans hfr⟩
      · rcases eq_or_ne i' i with rfl | hne
        · exact hr.2.1 j hij hjb
        · have hdisj_row : sigBase + i' * b + j < sigBase + i * b ∨
              sigBase + i * b + b ≤ sigBase + i' * b + j := by
            have : i' + 1 ≤ i := by omega
            have hmul := Nat.mul_le_mul_right b this
            rw [Nat.add_mul, Nat.one_mul] at hmul; omega
          rw [hr.2.2.1 _ hdisj_row]; exact hdone i' j (by omega) hij hjb
      · exact (hr.2.2.1 addr (by omega)).trans (hpres addr haddr))
    (n := b) (a := 0) (s := s)
    ⟨Nat.zero_add _, fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, rfl⟩
  have hcost : memoryCost (iterate rmqMicroOuterStep (arrBase, n, b, blk * b, sigBase) b 0) s ≤
      4 * (b * b) := by
    by_cases hb0 : b = 0
    · subst hb0; simp [iterate, memoryCost_pure]
    · have hc := memoryCost_iterate_le_of rmqMicroOuterStep (4 * b)
        (arrBase, n, b, blk * b, sigBase) (fun i t => by
          unfold rmqMicroOuterStep
          refine (memoryCost_write_bind_le (k := 4 * (b - 1 - i) + 0)
            fun _ t0 => ?_).trans (by omega)
          refine memoryCost_bind_le ?_ fun _ _ => (memoryCost_pure () _).le
          exact memoryCost_iterate_le_of rmqMicroInnerStep 4 _ (fun _ _ => by
            unfold rmqMicroInnerStep
            exact memoryCost_read_bind_le fun _ _ => memoryCost_ite_le
              (memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
                memoryCost_write_bind_le fun _ _ => by simp)
              (memoryCost_write_bind_le fun _ _ => by simp)) (b - 1 - i) (i + 1, i) t0) b 0 s
      calc memoryCost (iterate rmqMicroOuterStep (arrBase, n, b, blk * b, sigBase) b 0) s
          ≤ 4 * b * b := hc
        _ = 4 * (b * b) := by ring
  dsimp only; unfold rmqFillMicroProg
  rw [clientState_bind, clientState_pure]
  refine ⟨fun i j hij hjb => houter.2.1 i j (by have := houter.1; omega) hij hjb,
    houter.2.2.1, houter.2.2.2, ?_⟩
  rw [memoryCost_bind', memoryCost_pure]; exact hcost

private theorem rmqMicroOuterStep_realizes :
    Realizes .exact rmqMicroOuterStep
      (WordEncoding.encode (α := (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        let arrBase := d.1.1; let n := d.1.2.1; let b := d.1.2.2.1
        let blkStart := d.1.2.2.2.1; let sigBase := d.1.2.2.2.2; let i := d.2
        i < b ∧ Fits w (arrBase + n) ∧ Fits w (blkStart + b) ∧ Fits w (sigBase + b * b))
      (fun _ _ => 0) := by
  unfold rmqMicroOuterStep
  realize [rmqMicroInnerStep_realizes]
  all_goals
    obtain ⟨hib, hfa, hfbs, hfsig⟩ := h
    have hrow_hi : d.1.2.2.2.2 + d.2 * d.1.2.2.1 + d.1.2.2.1 ≤
        d.1.2.2.2.2 + d.1.2.2.1 * d.1.2.2.1 := by
      have := Nat.mul_le_mul_right d.1.2.2.1 (Nat.succ_le_of_lt hib)
      rw [Nat.succ_mul] at this; omega
    try exact hfsig.of_le (by omega)
    try omega
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (st : ℕ × ℕ) _ => st.1 + rem = d.1.2.2.1 ∧ st.2 < st.1) ?_ ?_
    · intro rem st t ⟨hsum, hbj⟩
      dsimp only
      refine ⟨?_, ?_⟩
      · repeat' constructor
        all_goals
          first
          | exact hfa
          | exact hfbs
          | exact hfsig.of_le hrow_hi
          | exact hfsig.of_le (by omega)
          | exact hbj
          | omega
      · unfold rmqMicroInnerStep; rw [clientResult_bind_read]; dsimp only
        split_ifs
        · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_write,
            clientResult_pure]; dsimp only
          split_ifs <;> exact ⟨by omega, by omega⟩
        · rw [clientResult_bind_write, clientResult_pure]; exact ⟨by omega, by omega⟩
    · exact ⟨by omega, Nat.lt_succ_self _⟩

/-- Exact Word-RAM realization of `rmqFillMicroProg`. -/
theorem rmqFillMicroProg_realizes :
    Realizes .exact rmqFillMicroProg (WordEncoding.encode (α := ℕ × ℕ × ℕ × ℕ × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ =>
        let arrBase := d.1; let n := d.2.1; let b := d.2.2.1
        let blkStart := d.2.2.2.1; let sigBase := d.2.2.2.2
        Fits w (arrBase + n) ∧ Fits w (blkStart + b) ∧ Fits w (sigBase + b * b))
      (fun _ _ => 0) := by
  unfold rmqFillMicroProg
  realize [rmqMicroOuterStep_realizes]
  obtain ⟨hfa, hfbs, hfsig⟩ := h
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem (i : ℕ) _ => i + rem = d.2.2.1) ?_ (Nat.zero_add _)
  intro rem i t hsum; dsimp only
  refine ⟨⟨by omega, hfa, hfbs, hfsig⟩, ?_⟩
  unfold rmqMicroOuterStep
  rw [clientResult_bind_write, clientResult_bind, clientResult_pure]; omega

/-- Admissibility of `rmqFillMicroProg`. -/
theorem validHistory_rmqFillMicroProg {w arrBase n b blkStart sigBase : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed w s) (hn : 1 ≤ n)
    (harr : arrBase + n ≤ s.frontier) (hsig : sigBase + b * b ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (rmqFillMicroProg (arrBase, n, b, blkStart, sigBase))) := by
  unfold rmqFillMicroProg
  have haux : ∀ m (i : ℕ) (t : Memory.State), i + m = b → t.frontier = s.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (iterate rmqMicroOuterStep (arrBase, n, b, blkStart, sigBase) m i)) := by
    intro m; induction m with
    | zero => intro _ _ _ _; exact validHistory_pure _ _ _
    | succ m ih =>
      intro i t hsum hfrt
      have hrow_hi : sigBase + i * b + b ≤ sigBase + b * b := by
        have := Nat.mul_le_mul_right b (show i + 1 ≤ b by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have hinner_v : ∀ m' (st : ℕ × ℕ) (u : Memory.State),
          st.1 + m' = b → st.2 < st.1 → u.frontier = s.frontier →
          (Memory.spec w).ValidHistory u
            ((Memory.spec w).clientHistory u
              (iterate rmqMicroInnerStep (arrBase, n, blkStart, sigBase + i * b, b) m' st)) := by
        intro m'; induction m' with
        | zero => intro _ _ _ _ _; exact validHistory_pure _ _ _
        | succ m' ihm =>
          intro st u hsum' hbj hfru
          have hsv : (Memory.spec w).ValidHistory u
              ((Memory.spec w).clientHistory u
                (rmqMicroInnerStep ((arrBase, n, blkStart, sigBase + i * b, b), st))) := by
            unfold rmqMicroInnerStep; dsimp only
            refine validHistory_read_bind (by omega) ?_
            refine validHistory_ite (fun hin => ?_) (fun _ => ?_)
            · refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
              have hfit : Fits w (if u.mem (arrBase + (blkStart + st.1)) <
                  u.mem (arrBase + (blkStart + st.2)) then st.1 else st.2) := by
                split_ifs <;> exact hwf.frontier_fits.of_le (by omega)
              exact validHistory_write_bind (by omega) hfit (validHistory_pure _ _ _)
            · exact validHistory_write_bind (by omega) (hwf.frontier_fits.of_le (by omega))
                (validHistory_pure _ _ _)
          refine validHistory_bind_step hsv ?_
          unfold rmqMicroInnerStep; dsimp only
          rw [clientResult_bind_read, clientState_bind_read]
          by_cases hin : blkStart + st.1 < n
          · rw [ite_eq_left hin, clientResult_bind_read, clientState_bind_read,
              clientResult_bind_read, clientState_bind_read, clientResult_bind_write,
              clientResult_pure, clientState_bind_write, clientState_pure]
            refine ihm _ _ (by omega) (by dsimp only; split_ifs <;> omega) hfru
          · rw [ite_eq_right hin, clientResult_bind_write, clientResult_pure,
              clientState_bind_write, clientState_pure]
            exact ihm _ _ (by omega) (by omega) hfru
      have hstep_v : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t
            (rmqMicroOuterStep ((arrBase, n, b, blkStart, sigBase), i))) := by
        unfold rmqMicroOuterStep; dsimp only
        refine validHistory_write_bind (by omega) (hwf.frontier_fits.of_le (by omega)) ?_
        exact validHistory_bind_step
          (hinner_v (b - 1 - i) (i + 1, i) _ (by omega) (Nat.lt_succ_self _) hfrt)
          (validHistory_pure _ _ _)
      refine validHistory_bind_step hstep_v ?_
      have hres : (Memory.spec 0).clientResult t
          (rmqMicroOuterStep ((arrBase, n, b, blkStart, sigBase), i)) = i + 1 := by
        unfold rmqMicroOuterStep
        rw [clientResult_bind_write, clientResult_bind, clientResult_pure]
      have hfr' : ((Memory.spec 0).clientState t
          (rmqMicroOuterStep ((arrBase, n, b, blkStart, sigBase), i))).frontier = s.frontier := by
        unfold rmqMicroOuterStep
        rw [clientState_bind_write, clientState_bind, clientState_pure]
        exact (frontier_iterate_eq_of rmqMicroInnerStep _ (fun _ u => by
          unfold rmqMicroInnerStep; rw [clientState_bind_read]; dsimp only
          split_ifs
          · rw [clientState_bind_read, clientState_bind_read, clientState_bind_write,
              clientState_pure]
          · rw [clientState_bind_write, clientState_pure]) _ _ _).trans hfrt
      rw [hres]; exact ih (i + 1) _ (by omega) hfr'
  exact validHistory_bind_step (haux b 0 s (Nat.zero_add _) rfl) (validHistory_pure _ _ _)


/-! ## Phase 5: Sparse table levels `1..K-1` (`rmqSparseTableProg`) -/

/-- One inner step filling `st[k, i]` from `st[k - 1, i]` and `st[k - 1, i + 2^(k-1)]`. -/
private def rmqSTInnerStep (d : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let arrBase := d.1.1
  let stBase := d.1.2.1
  let M := d.1.2.2.1
  let k := d.1.2.2.2.1
  let half := d.1.2.2.2.2
  let i := d.2
  let m1 ← Memory.read (stBase + (k - 1) * M + i)
  let m2 ← Memory.read (stBase + (k - 1) * M + (i + half))
  let v1 ← Memory.read (arrBase + m1)
  let v2 ← Memory.read (arrBase + m2)
  let best := if v2 < v1 then m2 else m1
  Memory.write (stBase + k * M + i) best
  pure (i + 1)

private theorem rmqSTInnerStep_realizes :
    Realizes .exact rmqSTInnerStep
      (WordEncoding.encode (α := (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let arrBase := d.1.1; let stBase := d.1.2.1; let M := d.1.2.2.1
        let k := d.1.2.2.2.1; let half := d.1.2.2.2.2; let i := d.2
        1 ≤ k ∧ i + half < M ∧
        Fits w (arrBase + s.mem (stBase + (k - 1) * M + i)) ∧
        Fits w (arrBase + s.mem (stBase + (k - 1) * M + (i + half))) ∧
        Fits w (stBase + k * M + M))
      (fun _ _ => 0) := by
  unfold rmqSTInnerStep; realize
  all_goals
    obtain ⟨hk1, hih, hfm1, hfm2, hfst⟩ := h
    have hkm_le : (d.1.2.2.2.1 - 1) * d.1.2.2.1 + d.1.2.2.1 ≤ d.1.2.2.2.1 * d.1.2.2.1 := by
      have h1 : (d.1.2.2.2.1 - 1 + 1) * d.1.2.2.1 = d.1.2.2.2.1 * d.1.2.2.1 := by
        rw [Nat.sub_add_cancel hk1]
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    first
    | exact hfm1
    | exact hfm2
    | exact hfst.of_le (by omega)
    | omega

/-- One level step filling row `k` (`1 ≤ k < K`) of the block-minima sparse table. -/
private def rmqSTLevelStep (d : RMQMeta × ℕ) : Memory.Prog ℕ := do
  let rmq := d.1
  let k := d.2
  let half ← Memory.read (rmq.powBase + (k - 1))
  let len ← Memory.read (rmq.powBase + k)
  let _ ← iterate rmqSTInnerStep (rmq.arrBase, rmq.stBase, rmq.M, k, half) (rmq.M + 1 - len) 0
  pure (k + 1)

private theorem rmqSTInnerStep_exec (arrBase stBase M k half i : ℕ) (t : Memory.State) :
    let prog := rmqSTInnerStep ((arrBase, stBase, M, k, half), i)
    let m1 := t.mem (stBase + (k - 1) * M + i)
    let m2 := t.mem (stBase + (k - 1) * M + (i + half))
    let best := if t.mem (arrBase + m2) < t.mem (arrBase + m1) then m2 else m1
    (Memory.spec 0).clientResult t prog = i + 1 ∧
    (Memory.spec 0).clientState t prog =
      ⟨Function.update t.mem (stBase + k * M + i) best, t.frontier⟩ := by
  unfold rmqSTInnerStep; dsimp only
  rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
    clientResult_bind_read, clientResult_bind_write, clientResult_pure,
    clientState_bind_read, clientState_bind_read, clientState_bind_read,
    clientState_bind_read, clientState_bind_write, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Fills sparse table levels `k = 1..K-1` from level `0`. -/
def rmqSparseTableProg (rmq : RMQMeta) : Memory.Prog Unit := do
  let _ ← iterate rmqSTLevelStep rmq (rmq.K - 1) 1
  pure ()

private theorem rmqSTLevelStep_spec {rmq : RMQMeta} {k : ℕ} {s : Memory.State}
    (hn : 1 ≤ rmq.n) (hb_eq : rmq.b = rmqBlockSize rmq.n) (hM_eq : rmq.M = rmqNumBlocks rmq.n)
    (hK_eq : rmq.K = rmqLevels rmq.n) (hk1 : 1 ≤ k) (hkK : k < rmq.K)
    (hdisj_arr : rmq.arrBase + rmq.n ≤ rmq.stBase ∨ rmq.stBase + rmq.K * rmq.M ≤ rmq.arrBase)
    (hpow : ∀ j < rmq.K, s.mem (rmq.powBase + j) = 2 ^ j)
    (hst_prev : ∀ i, i + 2 ^ (k - 1) ≤ rmq.M →
      IsLeftmostMin (fun x => s.mem (rmq.arrBase + x)) (i * rmq.b)
        (min ((i + 2 ^ (k - 1)) * rmq.b - 1) (rmq.n - 1))
        (s.mem (rmq.stBase + (k - 1) * rmq.M + i))) :
    let prog := rmqSTLevelStep (rmq, k)
    let s' := (Memory.spec 0).clientState s prog
    (Memory.spec 0).clientResult s prog = k + 1 ∧
    (∀ i, i + 2 ^ k ≤ rmq.M →
      IsLeftmostMin (fun x => s.mem (rmq.arrBase + x)) (i * rmq.b)
        (min ((i + 2 ^ k) * rmq.b - 1) (rmq.n - 1))
        (s'.mem (rmq.stBase + k * rmq.M + i))) ∧
    (∀ addr, (addr < rmq.stBase + k * rmq.M ∨ rmq.stBase + k * rmq.M + rmq.M ≤ addr) →
      s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost prog s ≤ 5 * rmq.M + 2 := by
  have hb : 1 ≤ rmq.b := hb_eq ▸ rmqBlockSize_pos rmq.n
  have ⟨hM1, hMn, hMlo, hMhi, _⟩ := hb_eq ▸ hM_eq ▸ rmqNumBlocks_bounds hn
  have h2k_le : 2 ^ k ≤ rmq.M :=
    hM_eq ▸ two_pow_le_rmqNumBlocks_of_lt_rmqLevels hn (hK_eq ▸ hkK)
  have h2k_eq : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]
    omega
  have hhalf_eq : s.mem (rmq.powBase + (k - 1)) = 2 ^ (k - 1) := hpow (k - 1) (by omega)
  have hlen_eq : s.mem (rmq.powBase + k) = 2 ^ k := hpow k hkK
  have hkm_le : (k - 1) * rmq.M + rmq.M ≤ k * rmq.M := by
    have h1 : (k - 1 + 1) * rmq.M = k * rmq.M := by rw [Nat.sub_add_cancel hk1]
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hkM_le : k * rmq.M + rmq.M ≤ rmq.K * rmq.M := by
    have := Nat.mul_le_mul_right rmq.M (Nat.succ_le_of_lt hkK)
    rw [Nat.succ_mul] at this; exact this
  set f := fun x => s.mem (rmq.arrBase + x)
  set cnt := rmq.M + 1 - 2 ^ k
  have hinv := iterate_invariant_of rmqSTInnerStep (rmq.arrBase, rmq.stBase, rmq.M, k, 2 ^ (k - 1))
    (fun rem (i : ℕ) t => i + rem = cnt ∧
      (∀ i' < i, IsLeftmostMin f (i' * rmq.b)
        (min ((i' + 2 ^ k) * rmq.b - 1) (rmq.n - 1)) (t.mem (rmq.stBase + k * rmq.M + i'))) ∧
      (∀ addr, (addr < rmq.stBase + k * rmq.M ∨ rmq.stBase + k * rmq.M + rmq.M ≤ addr) →
        t.mem addr = s.mem addr) ∧
      t.frontier = s.frontier)
    (fun rem i t ⟨hsum, hdone, hpres, hfr⟩ => by
      have hhalf_pos : 1 ≤ 2 ^ (k - 1) := Nat.two_pow_pos (k - 1)
      have hi_le : i + 2 ^ k ≤ rmq.M := by dsimp only [cnt] at hsum; omega
      have hm1_eq : t.mem (rmq.stBase + (k - 1) * rmq.M + i) =
          s.mem (rmq.stBase + (k - 1) * rmq.M + i) := hpres _ (by omega)
      have hm2_eq : t.mem (rmq.stBase + (k - 1) * rmq.M + (i + 2 ^ (k - 1))) =
          s.mem (rmq.stBase + (k - 1) * rmq.M + (i + 2 ^ (k - 1))) := hpres _ (by omega)
      have hmin1 := hst_prev i (by omega)
      have hmin2 := hst_prev (i + 2 ^ (k - 1)) (by omega)
      have hm1_lt : s.mem (rmq.stBase + (k - 1) * rmq.M + i) < rmq.n := by
        have := hmin1.m_le; omega
      have hm2_lt : s.mem (rmq.stBase + (k - 1) * rmq.M + (i + 2 ^ (k - 1))) < rmq.n := by
        have := hmin2.m_le; omega
      have hv1_eq : t.mem (rmq.arrBase + t.mem (rmq.stBase + (k - 1) * rmq.M + i)) =
          f (s.mem (rmq.stBase + (k - 1) * rmq.M + i)) := by
        rw [hm1_eq]; exact hpres _ (by rcases hdisj_arr with h | h <;> omega)
      have hv2_eq : t.mem (rmq.arrBase + t.mem (rmq.stBase + (k - 1) * rmq.M + (i + 2 ^ (k - 1)))) =
          f (s.mem (rmq.stBase + (k - 1) * rmq.M + (i + 2 ^ (k - 1)))) := by
        rw [hm2_eq]; exact hpres _ (by rcases hdisj_arr with h | h <;> omega)
      have hmid_lt : (i + 2 ^ (k - 1)) * rmq.b < rmq.n := by
        have hlt_M : i + 2 ^ (k - 1) ≤ rmq.M - 1 := by
          have : 1 ≤ 2 ^ (k - 1) := Nat.two_pow_pos _; omega
        have := Nat.mul_le_mul_right rmq.b hlt_M; omega
      have hmid_pos : 1 ≤ (i + 2 ^ (k - 1)) * rmq.b :=
        Nat.mul_pos (by have := Nat.two_pow_pos (k - 1); omega) hb
      have hmin1' : IsLeftmostMin f (i * rmq.b) ((i + 2 ^ (k - 1)) * rmq.b - 1)
          (s.mem (rmq.stBase + (k - 1) * rmq.M + i)) := by
        rwa [show min ((i + 2 ^ (k - 1)) * rmq.b - 1) (rmq.n - 1) =
            (i + 2 ^ (k - 1)) * rmq.b - 1 by omega] at hmin1
      have hmin2' : IsLeftmostMin f ((i + 2 ^ (k - 1)) * rmq.b - 1 + 1)
          (min ((i + 2 ^ k) * rmq.b - 1) (rmq.n - 1))
          (s.mem (rmq.stBase + (k - 1) * rmq.M + (i + 2 ^ (k - 1)))) := by
        rw [Nat.sub_add_cancel hmid_pos, show i + 2 ^ k = i + 2 ^ (k - 1) + 2 ^ (k - 1) by omega]
        exact hmin2
      have hcomb := IsLeftmostMin.combine_adj hmin1' hmin2'
      have ⟨hres_s, hst_s⟩ := rmqSTInnerStep_exec rmq.arrBase rmq.stBase rmq.M k (2 ^ (k - 1)) i t
      rw [hres_s, hst_s]
      refine ⟨by omega, fun i' hi' => ?_, fun addr haddr => ?_, hfr⟩
      · dsimp only
        rcases eq_or_ne i' i with rfl | hne
        · rw [Function.update_self, hv1_eq, hv2_eq, hm1_eq, hm2_eq]; exact hcomb
        · rw [Function.update_of_ne (by omega)]; exact hdone i' (by omega)
      · dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr haddr)
    (n := cnt) (a := 0) (s := s)
    ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, rfl⟩
  have hcost_in : memoryCost (iterate rmqSTInnerStep
      (rmq.arrBase, rmq.stBase, rmq.M, k, 2 ^ (k - 1)) cnt 0) s ≤ 5 * rmq.M := by
    have hstep_c : ∀ a t, memoryCost
        (rmqSTInnerStep ((rmq.arrBase, rmq.stBase, rmq.M, k, 2 ^ (k - 1)), a)) t ≤ 5 :=
      fun _ _ => by
        unfold rmqSTInnerStep
        exact memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
          memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
            memoryCost_write_bind_le fun _ => by simp
    have hc := memoryCost_iterate_le_of rmqSTInnerStep 5 _ hstep_c cnt 0 s
    have hcnt_le : cnt ≤ rmq.M := by
      have : 1 ≤ 2 ^ k := Nat.two_pow_pos k; dsimp only [cnt]; omega
    nlinarith
  dsimp only; unfold rmqSTLevelStep; dsimp only
  rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind, clientResult_pure,
    clientState_bind_read, clientState_bind_read, clientState_bind, clientState_pure,
    hhalf_eq, hlen_eq]
  refine ⟨rfl, fun i hi => hinv.2.1 i (by have := hinv.1; dsimp only [cnt] at this; omega),
    hinv.2.2.1, hinv.2.2.2, ?_⟩
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    hhalf_eq, hlen_eq, memoryCost_bind', memoryCost_pure]
  dsimp only [cnt] at hcost_in ⊢
  omega

private theorem rmqSTLevelStep_realizes :
    Realizes .exact rmqSTLevelStep (WordEncoding.encode (α := RMQMeta × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let rmq := d.1; let k := d.2
        1 ≤ rmq.n ∧ rmq.b = rmqBlockSize rmq.n ∧ rmq.M = rmqNumBlocks rmq.n ∧
        rmq.K = rmqLevels rmq.n ∧ 1 ≤ k ∧ k < rmq.K ∧
        (rmq.arrBase + rmq.n ≤ rmq.stBase ∨ rmq.stBase + rmq.K * rmq.M ≤ rmq.arrBase) ∧
        (∀ j < rmq.K, s.mem (rmq.powBase + j) = 2 ^ j) ∧
        (∀ i, i + 2 ^ (k - 1) ≤ rmq.M →
          s.mem (rmq.stBase + (k - 1) * rmq.M + i) < rmq.n) ∧
        Fits w (rmq.arrBase + rmq.n) ∧ Fits w (rmq.stBase + rmq.K * rmq.M) ∧
        Fits w (rmq.powBase + rmq.K))
      (fun _ _ => 0) := by
  unfold rmqSTLevelStep
  realize [rmqSTInnerStep_realizes]
  all_goals
    obtain ⟨hn, hb_eq, hM_eq, hK_eq, hk1, hkK, hdisj, hpow, hprev, hfa, hfst, hfpow⟩ := h
    have ⟨hM1, _, _, _, _⟩ := hb_eq ▸ hM_eq ▸ rmqNumBlocks_bounds hn
    have h2k_le : 2 ^ d.2 ≤ d.1.M :=
      hM_eq ▸ two_pow_le_rmqNumBlocks_of_lt_rmqLevels hn (hK_eq ▸ hkK)
    have h2k_eq : 2 ^ d.2 = 2 ^ (d.2 - 1) + 2 ^ (d.2 - 1) := by
      conv_lhs => rw [show d.2 = (d.2 - 1) + 1 by omega, Nat.pow_succ]
      omega
    have hkm_le : (d.2 - 1) * d.1.M + d.1.M ≤ d.2 * d.1.M := by
      have h1 : (d.2 - 1 + 1) * d.1.M = d.2 * d.1.M := by rw [Nat.sub_add_cancel hk1]
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hkM_le : d.2 * d.1.M + d.1.M ≤ d.1.K * d.1.M := by
      have := Nat.mul_le_mul_right d.1.M (Nat.succ_le_of_lt hkK)
      rw [Nat.succ_mul] at this; exact this
    have hKM_ge : d.1.M ≤ d.1.K * d.1.M := Nat.le_mul_of_pos_left _ (by omega)
    try rw [hpow (d.2 - 1) (by omega)]
    try rw [hpow d.2 hkK]
    try exact hfpow.of_le (by omega)
    try exact hfst.of_le (by omega)
    try omega
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (i : ℕ) t => i + rem = d.1.M + 1 - 2 ^ d.2 ∧
        (∀ addr, (addr < d.1.stBase + d.2 * d.1.M ∨ d.1.stBase + d.2 * d.1.M + d.1.M ≤ addr) →
          t.mem addr = s.mem addr))
      ?_ ⟨Nat.zero_add _, fun _ _ => rfl⟩
    intro rem i t ⟨hsum, hpres⟩
    have hhalf_pos : 1 ≤ 2 ^ (d.2 - 1) := Nat.two_pow_pos (d.2 - 1)
    have hi_le : i + 2 ^ d.2 ≤ d.1.M := by omega
    have hm1_eq : t.mem (d.1.stBase + (d.2 - 1) * d.1.M + i) =
        s.mem (d.1.stBase + (d.2 - 1) * d.1.M + i) := hpres _ (by omega)
    have hm2_eq : t.mem (d.1.stBase + (d.2 - 1) * d.1.M + (i + 2 ^ (d.2 - 1))) =
        s.mem (d.1.stBase + (d.2 - 1) * d.1.M + (i + 2 ^ (d.2 - 1))) := hpres _ (by omega)
    have hm1_lt := hprev i (by omega)
    have hm2_lt := hprev (i + 2 ^ (d.2 - 1)) (by omega)
    dsimp only
    refine ⟨⟨hk1, by omega,
      by rw [hm1_eq]; exact hfa.of_le (by omega),
      by rw [hm2_eq]; exact hfa.of_le (by omega), hfst.of_le (by omega)⟩, ?_⟩
    have ⟨hres_s, hst_s⟩ :=
      rmqSTInnerStep_exec d.1.arrBase d.1.stBase d.1.M d.2 (2 ^ (d.2 - 1)) i t
    rw [hres_s, hst_s]
    refine ⟨by omega, fun addr haddr => ?_⟩
    dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr haddr

private theorem isLeftmostMin_congr_arr {f g : ℕ → ℕ} {l r m n : ℕ}
    (hr : r < n) (heq : ∀ x < n, f x = g x) (h : IsLeftmostMin f l r m) :
    IsLeftmostMin g l r m :=
  ⟨h.le_m, h.m_le,
    fun u hu1 hu2 => by
      rw [← heq m (by have := h.m_le; omega), ← heq u (by omega)]; exact h.min_le u hu1 hu2,
    fun u hu1 hu2 => by
      rw [← heq m (by have := h.m_le; omega), ← heq u (by have := h.m_le; omega)]
      exact h.strict_left u hu1 hu2⟩

/-- Specification of `rmqSparseTableProg`. -/
theorem rmqSparseTableProg_spec {rmq : RMQMeta} {s : Memory.State}
    (hn : 1 ≤ rmq.n) (hb_eq : rmq.b = rmqBlockSize rmq.n) (hM_eq : rmq.M = rmqNumBlocks rmq.n)
    (hK_eq : rmq.K = rmqLevels rmq.n)
    (hdisj_arr : rmq.arrBase + rmq.n ≤ rmq.stBase ∨ rmq.stBase + rmq.K * rmq.M ≤ rmq.arrBase)
    (hdisj_pow : rmq.powBase + rmq.K ≤ rmq.stBase ∨ rmq.stBase + rmq.K * rmq.M ≤ rmq.powBase)
    (hpow : ∀ j < rmq.K, s.mem (rmq.powBase + j) = 2 ^ j)
    (hst0 : ∀ blk < rmq.M, IsLeftmostMin (fun x => s.mem (rmq.arrBase + x)) (blk * rmq.b)
      (min ((blk + 1) * rmq.b - 1) (rmq.n - 1)) (s.mem (rmq.stBase + blk))) :
    let s' := (Memory.spec 0).clientState s (rmqSparseTableProg rmq)
    (∀ k < rmq.K, ∀ i, i + 2 ^ k ≤ rmq.M →
      IsLeftmostMin (fun x => s.mem (rmq.arrBase + x)) (i * rmq.b)
        (min ((i + 2 ^ k) * rmq.b - 1) (rmq.n - 1))
        (s'.mem (rmq.stBase + k * rmq.M + i))) ∧
    (∀ addr, (addr < rmq.stBase + rmq.M ∨ rmq.stBase + rmq.K * rmq.M ≤ addr) →
      s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost (rmqSparseTableProg rmq) s ≤ 5 * (rmq.K * rmq.M) + 2 * rmq.K := by
  have hK1 : 1 ≤ rmq.K := hK_eq ▸ rmqLevels_pos rmq.n
  have hinv := iterate_invariant_of rmqSTLevelStep rmq
    (fun rem (k : ℕ) t => 1 ≤ k ∧ k + rem = rmq.K ∧
      (∀ j < k, ∀ i, i + 2 ^ j ≤ rmq.M →
        IsLeftmostMin (fun x => s.mem (rmq.arrBase + x)) (i * rmq.b)
          (min ((i + 2 ^ j) * rmq.b - 1) (rmq.n - 1))
          (t.mem (rmq.stBase + j * rmq.M + i))) ∧
      (∀ addr, (addr < rmq.stBase + rmq.M ∨ rmq.stBase + rmq.K * rmq.M ≤ addr) →
        t.mem addr = s.mem addr) ∧
      t.frontier = s.frontier)
    (fun rem k t ⟨hk1, hsum, hst, hpres, hfr⟩ => by
      have hkM_le : k * rmq.M + rmq.M ≤ rmq.K * rmq.M := by
        have := Nat.mul_le_mul_right rmq.M (Nat.succ_le_of_lt (by omega : k < rmq.K))
        rw [Nat.succ_mul] at this; exact this
      have hM_le_kM : rmq.M ≤ k * rmq.M := Nat.le_mul_of_pos_left _ hk1
      have ht_arr : ∀ x < rmq.n, t.mem (rmq.arrBase + x) = s.mem (rmq.arrBase + x) := fun x hx =>
        hpres _ (by rcases hdisj_arr with h | h <;> omega)
      have ht_pow : ∀ j < rmq.K, t.mem (rmq.powBase + j) = 2 ^ j := fun j hj =>
        (hpres _ (by rcases hdisj_pow with h | h <;> omega)).trans (hpow j hj)
      have hst_prev : ∀ i, i + 2 ^ (k - 1) ≤ rmq.M →
          IsLeftmostMin (fun x => t.mem (rmq.arrBase + x)) (i * rmq.b)
            (min ((i + 2 ^ (k - 1)) * rmq.b - 1) (rmq.n - 1))
            (t.mem (rmq.stBase + (k - 1) * rmq.M + i)) := fun i hi =>
        isLeftmostMin_congr_arr (by omega) (fun x hx => (ht_arr x hx).symm)
          (hst (k - 1) (by omega) i hi)
      have hstep :=
        rmqSTLevelStep_spec hn hb_eq hM_eq hK_eq hk1 (by omega) hdisj_arr ht_pow hst_prev
      rw [hstep.1]
      refine ⟨by omega, by omega, fun j hj i hi => ?_, fun addr haddr => ?_,
        hstep.2.2.2.1.trans hfr⟩
      · rcases eq_or_ne j k with rfl | hne
        · exact isLeftmostMin_congr_arr (by omega) ht_arr (hstep.2.1 i hi)
        · have hjM_le : j * rmq.M + rmq.M ≤ k * rmq.M := by
            have := Nat.mul_le_mul_right rmq.M (Nat.succ_le_of_lt (by omega : j < k))
            rw [Nat.succ_mul] at this; exact this
          have hi_lt : i < rmq.M := by have := Nat.two_pow_pos j; omega
          rw [hstep.2.2.1 _ (by omega)]
          exact hst j (by omega) i hi
      · exact (hstep.2.2.1 addr (by omega)).trans (hpres addr haddr))
    (n := rmq.K - 1) (a := 1) (s := s)
    ⟨le_rfl, by omega, fun j hj i hi => by
      obtain rfl : j = 0 := by omega
      simpa using hst0 i (by omega), fun _ _ => rfl, rfl⟩
  have hcost_st : memoryCost (iterate rmqSTLevelStep rmq (rmq.K - 1) 1) s ≤
      5 * (rmq.K * rmq.M) + 2 * rmq.K := by
    have hpot := memoryCost_iterate_le_potential rmqSTLevelStep rmq
      (I := fun rem (k : ℕ) t => 1 ≤ k ∧ k + rem = rmq.K ∧
        (∀ j < k, ∀ i, i + 2 ^ j ≤ rmq.M →
          IsLeftmostMin (fun x => s.mem (rmq.arrBase + x)) (i * rmq.b)
            (min ((i + 2 ^ j) * rmq.b - 1) (rmq.n - 1))
            (t.mem (rmq.stBase + j * rmq.M + i))) ∧
        (∀ addr, (addr < rmq.stBase + rmq.M ∨ rmq.stBase + rmq.K * rmq.M ≤ addr) →
          t.mem addr = s.mem addr))
      (Φ := fun _ _ => 0) (c := 5 * rmq.M + 2)
      (fun rem k t ⟨hk1, hsum, hst, hpres⟩ => by
        have hkM_le : k * rmq.M + rmq.M ≤ rmq.K * rmq.M := by
          have := Nat.mul_le_mul_right rmq.M (Nat.succ_le_of_lt (by omega : k < rmq.K))
          rw [Nat.succ_mul] at this; exact this
        have hM_le_kM : rmq.M ≤ k * rmq.M := Nat.le_mul_of_pos_left _ hk1
        have ht_arr : ∀ x < rmq.n, t.mem (rmq.arrBase + x) = s.mem (rmq.arrBase + x) := fun x hx =>
          hpres _ (by rcases hdisj_arr with h | h <;> omega)
        have ht_pow : ∀ j < rmq.K, t.mem (rmq.powBase + j) = 2 ^ j := fun j hj =>
          (hpres _ (by rcases hdisj_pow with h | h <;> omega)).trans (hpow j hj)
        have hst_prev : ∀ i, i + 2 ^ (k - 1) ≤ rmq.M →
            IsLeftmostMin (fun x => t.mem (rmq.arrBase + x)) (i * rmq.b)
              (min ((i + 2 ^ (k - 1)) * rmq.b - 1) (rmq.n - 1))
              (t.mem (rmq.stBase + (k - 1) * rmq.M + i)) := fun i hi =>
          isLeftmostMin_congr_arr (by omega) (fun x hx => (ht_arr x hx).symm)
            (hst (k - 1) (by omega) i hi)
        have hstep :=
          rmqSTLevelStep_spec hn hb_eq hM_eq hK_eq hk1 (by omega) hdisj_arr ht_pow hst_prev
        rw [hstep.1]
        refine ⟨⟨by omega, by omega, fun j hj i hi => ?_, fun addr haddr =>
          (hstep.2.2.1 addr (by omega)).trans (hpres addr haddr)⟩, hstep.2.2.2.2⟩
        rcases eq_or_ne j k with rfl | hne
        · exact isLeftmostMin_congr_arr (by omega) ht_arr (hstep.2.1 i hi)
        · have hjM_le : j * rmq.M + rmq.M ≤ k * rmq.M := by
            have := Nat.mul_le_mul_right rmq.M (Nat.succ_le_of_lt (by omega : j < k))
            rw [Nat.succ_mul] at this; exact this
          have hi_lt : i < rmq.M := by have := Nat.two_pow_pos j; omega
          rw [hstep.2.2.1 _ (by omega)]
          exact hst j (by omega) i hi)
      (rmq.K - 1) 1 s ⟨le_rfl, by omega, fun j hj i hi => by
        obtain rfl : j = 0 := by omega
        simpa using hst0 i (by omega), fun _ _ => rfl⟩
    have hmul : (5 * rmq.M + 2) * (rmq.K - 1) ≤ 5 * (rmq.K * rmq.M) + 2 * rmq.K := by
      have : (5 * rmq.M + 2) * (rmq.K - 1) ≤ (5 * rmq.M + 2) * rmq.K :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      nlinarith
    omega
  dsimp only; unfold rmqSparseTableProg
  rw [clientState_bind, clientState_pure]
  refine ⟨fun k hk i hi => hinv.2.2.1 k (by have := hinv.2.1; omega) i hi,
    hinv.2.2.2.1, hinv.2.2.2.2, ?_⟩
  rw [memoryCost_bind', memoryCost_pure]; exact hcost_st

/-- Exact Word-RAM realization of `rmqSparseTableProg`. -/
theorem rmqSparseTableProg_realizes :
    Realizes .exact rmqSparseTableProg (WordEncoding.encode (α := RMQMeta))
      (WordEncoding.encode (α := Unit))
      (fun w rmq s =>
        1 ≤ rmq.n ∧ rmq.b = rmqBlockSize rmq.n ∧ rmq.M = rmqNumBlocks rmq.n ∧
        rmq.K = rmqLevels rmq.n ∧
        (rmq.arrBase + rmq.n ≤ rmq.stBase ∨ rmq.stBase + rmq.K * rmq.M ≤ rmq.arrBase) ∧
        (rmq.powBase + rmq.K ≤ rmq.stBase ∨ rmq.stBase + rmq.K * rmq.M ≤ rmq.powBase) ∧
        (∀ j < rmq.K, s.mem (rmq.powBase + j) = 2 ^ j) ∧
        (∀ blk < rmq.M, IsLeftmostMin (fun x => s.mem (rmq.arrBase + x)) (blk * rmq.b)
          (min ((blk + 1) * rmq.b - 1) (rmq.n - 1)) (s.mem (rmq.stBase + blk))) ∧
        Fits w (rmq.arrBase + rmq.n) ∧ Fits w (rmq.stBase + rmq.K * rmq.M) ∧
        Fits w (rmq.powBase + rmq.K))
      (fun _ _ => 0) := by
  unfold rmqSparseTableProg
  realize [rmqSTLevelStep_realizes]
  · exact h.2.2.2.2.2.2.2.2.1.of_le (by have := h.1; omega)
  · exact h.2.2.2.1 ▸ rmqLevels_pos d.n
  obtain ⟨hn, hb_eq, hM_eq, hK_eq, hdisj_arr, hdisj_pow, hpow, hst0, hfa, hfst, hfpow⟩ := h
  have hK1 : 1 ≤ d.K := hK_eq ▸ rmqLevels_pos d.n
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem (k : ℕ) t => 1 ≤ k ∧ k + rem = d.K ∧
      (∀ j < k, ∀ i, i + 2 ^ j ≤ d.M →
        IsLeftmostMin (fun x => s.mem (d.arrBase + x)) (i * d.b)
          (min ((i + 2 ^ j) * d.b - 1) (d.n - 1)) (t.mem (d.stBase + j * d.M + i))) ∧
      (∀ addr, (addr < d.stBase + d.M ∨ d.stBase + d.K * d.M ≤ addr) →
        t.mem addr = s.mem addr))
    ?_ ?_
  · intro rem k t ⟨hk1, hsum, hst, hpres⟩
    have hkM_le : k * d.M + d.M ≤ d.K * d.M := by
      have := Nat.mul_le_mul_right d.M (Nat.succ_le_of_lt (by omega : k < d.K))
      rw [Nat.succ_mul] at this; exact this
    have hM_le_kM : d.M ≤ k * d.M := Nat.le_mul_of_pos_left _ hk1
    have ht_arr : ∀ x < d.n, t.mem (d.arrBase + x) = s.mem (d.arrBase + x) := fun x hx =>
      hpres _ (by rcases hdisj_arr with h | h <;> omega)
    have ht_pow : ∀ j < d.K, t.mem (d.powBase + j) = 2 ^ j := fun j hj =>
      (hpres _ (by rcases hdisj_pow with h | h <;> omega)).trans (hpow j hj)
    have hst_prev : ∀ i, i + 2 ^ (k - 1) ≤ d.M →
        IsLeftmostMin (fun x => t.mem (d.arrBase + x)) (i * d.b)
          (min ((i + 2 ^ (k - 1)) * d.b - 1) (d.n - 1))
          (t.mem (d.stBase + (k - 1) * d.M + i)) := fun i hi =>
      isLeftmostMin_congr_arr (by omega) (fun x hx => (ht_arr x hx).symm)
        (hst (k - 1) (by omega) i hi)
    have hstep :=
      rmqSTLevelStep_spec hn hb_eq hM_eq hK_eq hk1 (by omega) hdisj_arr ht_pow hst_prev
    dsimp only
    refine ⟨⟨hn, hb_eq, hM_eq, hK_eq, hk1, by omega, hdisj_arr, ht_pow,
      fun i hi => by have := (hst_prev i hi).m_le; omega, hfa, hfst, hfpow⟩, ?_⟩
    rw [hstep.1]
    refine ⟨by omega, by omega, fun j hj i hi => ?_, fun addr haddr =>
      (hstep.2.2.1 addr (by omega)).trans (hpres addr haddr)⟩
    rcases eq_or_ne j k with rfl | hne
    · exact isLeftmostMin_congr_arr (by omega) ht_arr (hstep.2.1 i hi)
    · have hjM_le : j * d.M + d.M ≤ k * d.M := by
        have := Nat.mul_le_mul_right d.M (Nat.succ_le_of_lt (by omega : j < k))
        rw [Nat.succ_mul] at this; exact this
      have hi_lt : i < d.M := by have := Nat.two_pow_pos j; omega
      rw [hstep.2.2.1 _ (by omega)]
      exact hst j (by omega) i hi
  · refine ⟨le_rfl, by omega, fun j hj i hi => ?_, fun _ _ => rfl⟩
    obtain rfl : j = 0 := by omega
    simpa using hst0 i (by omega)

/-- Admissibility of `rmqSparseTableProg`. -/
theorem validHistory_rmqSparseTableProg {w : ℕ} {rmq : RMQMeta} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hn : 1 ≤ rmq.n) (hb_eq : rmq.b = rmqBlockSize rmq.n) (hM_eq : rmq.M = rmqNumBlocks rmq.n)
    (hK_eq : rmq.K = rmqLevels rmq.n)
    (hdisj_arr : rmq.arrBase + rmq.n ≤ rmq.stBase ∨ rmq.stBase + rmq.K * rmq.M ≤ rmq.arrBase)
    (hdisj_pow : rmq.powBase + rmq.K ≤ rmq.stBase ∨ rmq.stBase + rmq.K * rmq.M ≤ rmq.powBase)
    (hpow : ∀ j < rmq.K, s.mem (rmq.powBase + j) = 2 ^ j)
    (hst0 : ∀ blk < rmq.M, IsLeftmostMin (fun x => s.mem (rmq.arrBase + x)) (blk * rmq.b)
      (min ((blk + 1) * rmq.b - 1) (rmq.n - 1)) (s.mem (rmq.stBase + blk)))
    (harr : rmq.arrBase + rmq.n ≤ s.frontier) (hst_fr : rmq.stBase + rmq.K * rmq.M ≤ s.frontier)
    (hpow_fr : rmq.powBase + rmq.K ≤ s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (rmqSparseTableProg rmq)) := by
  have hK1 : 1 ≤ rmq.K := hK_eq ▸ rmqLevels_pos rmq.n
  unfold rmqSparseTableProg
  have haux : ∀ m k (t : Memory.State), 1 ≤ k → k + m = rmq.K →
      (∀ j < k, ∀ i, i + 2 ^ j ≤ rmq.M →
        IsLeftmostMin (fun x => s.mem (rmq.arrBase + x)) (i * rmq.b)
          (min ((i + 2 ^ j) * rmq.b - 1) (rmq.n - 1)) (t.mem (rmq.stBase + j * rmq.M + i))) →
      (∀ addr, (addr < rmq.stBase + rmq.M ∨ rmq.stBase + rmq.K * rmq.M ≤ addr) →
        t.mem addr = s.mem addr) →
      t.frontier = s.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate rmqSTLevelStep rmq m k)) := by
    intro m; induction m with
    | zero => intro _ _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ m ih =>
      intro k t hk1 hsum hst hpres hfrt
      have hkM_le : k * rmq.M + rmq.M ≤ rmq.K * rmq.M := by
        have := Nat.mul_le_mul_right rmq.M (Nat.succ_le_of_lt (by omega : k < rmq.K))
        rw [Nat.succ_mul] at this; exact this
      have hkm_le : (k - 1) * rmq.M + rmq.M ≤ k * rmq.M := by
        have h1 : (k - 1 + 1) * rmq.M = k * rmq.M := by rw [Nat.sub_add_cancel hk1]
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hM_le_kM : rmq.M ≤ k * rmq.M := Nat.le_mul_of_pos_left _ hk1
      have ht_arr : ∀ x < rmq.n, t.mem (rmq.arrBase + x) = s.mem (rmq.arrBase + x) := fun x hx =>
        hpres _ (by rcases hdisj_arr with h | h <;> omega)
      have ht_pow : ∀ j < rmq.K, t.mem (rmq.powBase + j) = 2 ^ j := fun j hj =>
        (hpres _ (by rcases hdisj_pow with h | h <;> omega)).trans (hpow j hj)
      have hst_prev : ∀ i, i + 2 ^ (k - 1) ≤ rmq.M →
          IsLeftmostMin (fun x => t.mem (rmq.arrBase + x)) (i * rmq.b)
            (min ((i + 2 ^ (k - 1)) * rmq.b - 1) (rmq.n - 1))
            (t.mem (rmq.stBase + (k - 1) * rmq.M + i)) := fun i hi =>
        isLeftmostMin_congr_arr (by omega) (fun x hx => (ht_arr x hx).symm)
          (hst (k - 1) (by omega) i hi)
      have hstep :=
        rmqSTLevelStep_spec hn hb_eq hM_eq hK_eq hk1 (by omega) hdisj_arr ht_pow hst_prev
      have ⟨hM1, _, _, _, _⟩ := hb_eq ▸ hM_eq ▸ rmqNumBlocks_bounds hn
      have h2k_le : 2 ^ k ≤ rmq.M :=
        hM_eq ▸ two_pow_le_rmqNumBlocks_of_lt_rmqLevels hn (by rw [← hK_eq]; omega)
      have h2k_eq : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]
        omega
      have hstep_v : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (rmqSTLevelStep (rmq, k))) := by
        unfold rmqSTLevelStep; dsimp only
        refine validHistory_read_bind (by omega) ?_
        refine validHistory_read_bind (by omega) ?_
        rw [ht_pow (k - 1) (by omega), ht_pow k (by omega)]
        have hin_v : ∀ rem i (u : Memory.State), i + rem = rmq.M + 1 - 2 ^ k →
            (∀ addr, (addr < rmq.stBase + k * rmq.M ∨ rmq.stBase + k * rmq.M + rmq.M ≤ addr) →
              u.mem addr = t.mem addr) →
            u.frontier = s.frontier →
            (Memory.spec w).ValidHistory u
              ((Memory.spec w).clientHistory u
                (iterate rmqSTInnerStep
                  (rmq.arrBase, rmq.stBase, rmq.M, k, 2 ^ (k - 1)) rem i)) := by
          intro rem; induction rem with
          | zero => intro _ _ _ _ _; exact validHistory_pure _ _ _
          | succ rem ihr =>
            intro i u hsumi hpresu hfru
            have hhalf_pos : 1 ≤ 2 ^ (k - 1) := Nat.two_pow_pos (k - 1)
            have hi_le : i + 2 ^ k ≤ rmq.M := by omega
            have hm1_eq : u.mem (rmq.stBase + (k - 1) * rmq.M + i) =
                t.mem (rmq.stBase + (k - 1) * rmq.M + i) := hpresu _ (by omega)
            have hm2_eq : u.mem (rmq.stBase + (k - 1) * rmq.M + (i + 2 ^ (k - 1))) =
                t.mem (rmq.stBase + (k - 1) * rmq.M + (i + 2 ^ (k - 1))) := hpresu _ (by omega)
            have hm1_lt : t.mem (rmq.stBase + (k - 1) * rmq.M + i) < rmq.n := by
              have := (hst_prev i (by omega)).m_le; omega
            have hm2_lt : t.mem (rmq.stBase + (k - 1) * rmq.M + (i + 2 ^ (k - 1))) < rmq.n := by
              have := (hst_prev (i + 2 ^ (k - 1)) (by omega)).m_le; omega
            have hv1 : (Memory.spec w).ValidHistory u
                ((Memory.spec w).clientHistory u
                  (rmqSTInnerStep ((rmq.arrBase, rmq.stBase, rmq.M, k, 2 ^ (k - 1)), i))) := by
              unfold rmqSTInnerStep; dsimp only
              refine validHistory_read_bind (by omega) ?_
              refine validHistory_read_bind (by omega) ?_
              rw [hm1_eq, hm2_eq]
              refine validHistory_read_bind (by omega) ?_
              refine validHistory_read_bind (by omega) ?_
              refine validHistory_write_bind (by omega) ?_ (validHistory_pure _ _ _)
              exact hwf.frontier_fits.of_le (by split_ifs <;> omega)
            refine validHistory_bind_step hv1 ?_
            have ⟨hres_s, hst_s⟩ :=
              rmqSTInnerStep_exec rmq.arrBase rmq.stBase rmq.M k (2 ^ (k - 1)) i u
            rw [hres_s, hst_s]
            refine ihr (i + 1) _ (by omega) (fun addr haddr => ?_) hfru
            dsimp only; rw [Function.update_of_ne (by omega)]; exact hpresu addr haddr
        exact validHistory_bind_step (hin_v _ 0 t (Nat.zero_add _) (fun _ _ => rfl) hfrt)
          (validHistory_pure _ _ _)
      refine validHistory_bind_step hstep_v ?_
      rw [hstep.1]
      refine ih (k + 1) _ (by omega) (by omega) (fun j hj i hi => ?_)
        (fun addr haddr => (hstep.2.2.1 addr (by omega)).trans (hpres addr haddr))
        (hstep.2.2.2.1.trans hfrt)
      rcases eq_or_ne j k with rfl | hne
      · have h2 := hstep.2.1 i hi
        refine ⟨h2.le_m, h2.m_le, fun u hu1 hu2 => ?_, fun u hu1 hu2 => ?_⟩
        · rw [← ht_arr _ (by have := h2.m_le; omega), ← ht_arr _ (by omega)]
          exact h2.min_le u hu1 hu2
        · rw [← ht_arr _ (by have := h2.m_le; omega), ← ht_arr _ (by have := h2.m_le; omega)]
          exact h2.strict_left u hu1 hu2
      · have hjM_le : j * rmq.M + rmq.M ≤ k * rmq.M := by
          have := Nat.mul_le_mul_right rmq.M (Nat.succ_le_of_lt (by omega : j < k))
          rw [Nat.succ_mul] at this; exact this
        have hi_lt : i < rmq.M := by have := Nat.two_pow_pos j; omega
        rw [hstep.2.2.1 _ (by omega)]
        exact hst j (by omega) i hi
  exact validHistory_bind_step
    (haux (rmq.K - 1) 1 s le_rfl (by omega) (fun j hj i hi => by
      obtain rfl : j = 0 := by omega
      simpa using hst0 i (by omega)) (fun _ _ => rfl) rfl)
    (validHistory_pure _ _ _)


end Papers.arxiv_1810_02099
