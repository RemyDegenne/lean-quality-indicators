module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divesh Aggarwal, Dexter Kwan, "Quantum
   Worst-Case to Average-Case Reduction for Matrix-Vector Multiplication", arXiv:2510.15721,
   https://arxiv.org/abs/2510.15721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15721.CtrlCircuitOps
public import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch
import CslibFrontier.Computability.QueryComplexity.Quantum.Search
import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Foundations.Data.BitString.Sign
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Matrix-Vector Product Verification (Lemma 3.7)

This file compiles `Cslib.Quantum.orSearch` (Boyer–Brassard–Høyer–Tapp unknown-number Grover
search from `CslibFrontier`) into controlled `MvMOracleOp` circuits (`CtrlCircuit`) and proves
**Lemma 3.7** (`noisy_quantum_mvpv` and `noisy_quantum_mvpv_oracle`): given matrix oracle access
to `M ∈ F^{m × n}`, vector `v ∈ F^n`, and claimed product `z ∈ F^m`, one stage of quantum
matrix-vector product verification makes `8 * n * orRange m ≤ 32 * n * (√m + 1)` controlled
matrix oracle calls (`O(n √m)`), accepts with probability `1` when `M *ᵥ v = z`, and rejects
with probability at least `2 / 3` when `M *ᵥ v ≠ z`. Repeating `O(log(1 / ε))` times reduces the
one-sided error to `ε`, yielding Lemma 3.7 with zero false negatives and `O(n^{3/2} log(1 / ε))`
matrix queries on `n × n` inputs.
-/

namespace Papers.arxiv_2510_15721

open scoped BigOperators
open Finset Matrix Cslib.Quantum Cslib.BitString CtrlCircuit

section PhaseOracleCompiler

/-- Oracle operation schedule for simulating `T` calls to a phase oracle on rows of `M *ᵥ v`:
`4 * n` alternating `(matFwd, matInv)` queries per phase-oracle call (`2 * n` to accumulate
`(M *ᵥ v) i`, then `2 * n` to uncompute the accumulator). -/
public def mvpvOps (n T : ℕ) : List MvMOracleOp :=
  List.ofFn fun idx : Fin (4 * n * T) =>
    if idx.val % 2 = 0 then MvMOracleOp.matFwd else MvMOracleOp.matInv

public theorem mvpvOps_length (n T : ℕ) : (mvpvOps n T).length = 4 * n * T := by
  simp [mvpvOps]

public theorem mvpvOps_countP_isMatrix (n T : ℕ) :
    (mvpvOps n T).countP MvMOracleOp.isMatrix = 4 * n * T := by
  have hall : ∀ op ∈ mvpvOps n T, op.isMatrix = true := by
    intro op hop
    simp only [mvpvOps, List.mem_ofFn] at hop
    rcases hop with ⟨idx, rfl⟩
    split_ifs <;> rfl
  rw [List.countP_eq_length.mpr hall, mvpvOps_length]

public theorem mvpvOps_countP_not_isMatrix (n T : ℕ) :
    (mvpvOps n T).countP (fun op => !op.isMatrix) = 0 := by
  rw [List.countP_eq_zero]
  intro op hop
  simp only [mvpvOps, List.mem_ofFn] at hop
  rcases hop with ⟨idx, rfl⟩
  split_ifs <;> decide

private noncomputable def linIsoToEquiv {α : Type*} [Fintype α]
    (U : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
  { LinearEquiv.ofInjectiveEndo U.toLinearMap U.injective with
    norm_map' := U.norm_map }

private theorem linIsoToEquiv_apply {α : Type*} [Fintype α]
    (U : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α) (ψ : EuclideanSpace ℂ α) :
    linIsoToEquiv U ψ = U ψ := rfl

private theorem permUnitary_symm_ofLp {α : Type*} [Fintype α] (e : Equiv.Perm α)
    (ψ : EuclideanSpace ℂ α) (a : α) :
    ((permUnitary e).symm ψ).ofLp a = ψ.ofLp (e a) := by
  have h := permUnitary_apply e ((permUnitary e).symm ψ) (e a)
  simpa using h.symm

private def phaseEquiv (m n : ℕ) (F W : Type) :
    CtrlBasis m n F Bool (Bool × W × F) ≃
      (Bool × Fin n × F × (Bool × Fin n × F) × Bool × F) × (Fin m × Bool × W) where
  toFun := fun ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, ⟨b, w, acc⟩⟩ =>
    (⟨cm, j, zm, vc, out, acc⟩, ⟨i, b, w⟩)
  invFun := fun (⟨cm, j, zm, vc, out, acc⟩, ⟨i, b, w⟩) =>
    ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, ⟨b, w, acc⟩⟩
  left_inv := fun ⟨⟨_, ⟨_, _⟩, _⟩, _, _, ⟨_, _, _⟩⟩ => rfl
  right_inv := fun (⟨_, _, _, _, _, _⟩, ⟨_, _, _⟩) => rfl

private def setColPerm {m n : ℕ} {F W : Type} [NeZero n] (c : Fin n) :
    Equiv.Perm (CtrlBasis m n F Bool (Bool × W × F)) where
  toFun := fun ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, w⟩ => ⟨⟨cm, ⟨i, j + c⟩, zm⟩, vc, out, w⟩
  invFun := fun ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, w⟩ => ⟨⟨cm, ⟨i, j - c⟩, zm⟩, vc, out, w⟩
  left_inv := fun ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, w⟩ => by simp
  right_inv := fun ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, w⟩ => by simp

private def accAddPerm {m n : ℕ} {F W : Type} [CommRing F] (v : Fin n → F) (c : Fin n) :
    Equiv.Perm (CtrlBasis m n F Bool (Bool × W × F)) where
  toFun := fun ⟨⟨cm, ij, zm⟩, vc, out, ⟨b, w, acc⟩⟩ =>
    ⟨⟨cm, ij, zm⟩, vc, out, ⟨b, w, acc + zm * v c⟩⟩
  invFun := fun ⟨⟨cm, ij, zm⟩, vc, out, ⟨b, w, acc⟩⟩ =>
    ⟨⟨cm, ij, zm⟩, vc, out, ⟨b, w, acc - zm * v c⟩⟩
  left_inv := fun ⟨⟨cm, ij, zm⟩, vc, out, ⟨b, w, acc⟩⟩ => by simp
  right_inv := fun ⟨⟨cm, ij, zm⟩, vc, out, ⟨b, w, acc⟩⟩ => by simp

private def accSubPerm {m n : ℕ} {F W : Type} [CommRing F] (v : Fin n → F) (c : Fin n) :
    Equiv.Perm (CtrlBasis m n F Bool (Bool × W × F)) where
  toFun := fun ⟨⟨cm, ij, zm⟩, vc, out, ⟨b, w, acc⟩⟩ =>
    ⟨⟨cm, ij, zm⟩, vc, out, ⟨b, w, acc - zm * v c⟩⟩
  invFun := fun ⟨⟨cm, ij, zm⟩, vc, out, ⟨b, w, acc⟩⟩ =>
    ⟨⟨cm, ij, zm⟩, vc, out, ⟨b, w, acc + zm * v c⟩⟩
  left_inv := fun ⟨⟨cm, ij, zm⟩, vc, out, ⟨b, w, acc⟩⟩ => by simp
  right_inv := fun ⟨⟨cm, ij, zm⟩, vc, out, ⟨b, w, acc⟩⟩ => by simp

private def acceptFlipPerm {m n : ℕ} {F W : Type} [DecidableEq W]
    (S : Finset (Fin m × Bool × W)) :
    Equiv.Perm (CtrlBasis m n F Bool (Bool × W × F)) where
  toFun := fun ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, ⟨b, w, acc⟩⟩ =>
    ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, if (i, b, w) ∈ S then !out else out, ⟨b, w, acc⟩⟩
  invFun := fun ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, ⟨b, w, acc⟩⟩ =>
    ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, if (i, b, w) ∈ S then !out else out, ⟨b, w, acc⟩⟩
  left_inv := fun ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, ⟨b, w, acc⟩⟩ => by
    dsimp only; split_ifs <;> simp
  right_inv := fun ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, ⟨b, w, acc⟩⟩ => by
    dsimp only; split_ifs <;> simp

/-- Compile any `T`-query phase-oracle quantum algorithm `(U, ψ₀, S)` over `Fin m` into a
`CtrlCircuit` evaluating the predicate `x i := decide ((M *ᵥ v) i ≠ z i)` via `4 * n * T`
controlled matrix oracle calls (`0` vector oracle calls). The output bit is `true` when the
underlying search algorithm rejects (`∉ S`, certifying `M *ᵥ v = z`) and `false` when it accepts
(`∈ S`, finding a witness row `i` with `(M *ᵥ v) i ≠ z i`). -/
public noncomputable def compilePhaseQueryAlg {m n : ℕ} {F : Type}
    [CommRing F] [Fintype F] [DecidableEq F]
    {W : Type} [Fintype W] [DecidableEq W]
    (_hm : 0 < m) (hn : 0 < n) (v : Fin n → F) (z : Fin m → F)
    (T : ℕ) (U : ℕ → State m W →ₗᵢ[ℂ] State m W)
    (ψ₀ : State m W) (hψ₀ : ‖ψ₀‖ = 1) (S : Finset (Fin m × Bool × W)) :
    CtrlCircuit m n F Bool (Bool × W × F) (mvpvOps n T) :=
  have : NeZero n := ⟨hn.ne'⟩
  let restZero : Bool × Fin n × F × (Bool × Fin n × F) × Bool × F :=
    ⟨true, 0, 0, ⟨false, 0, 0⟩, true, 0⟩
  let embed (φ : State m W) : CtrlState m n F Bool (Bool × W × F) :=
    WithLp.toLp 2 fun b =>
      if (phaseEquiv m n F W b).1 = restZero then φ.ofLp (phaseEquiv m n F W b).2 else 0
  let liftU (V : State m W ≃ₗᵢ[ℂ] State m W) :
      CtrlState m n F Bool (Bool × W × F) ≃ₗᵢ[ℂ] CtrlState m n F Bool (Bool × W × F) :=
    conjEquiv (phaseEquiv m n F W)
      (liftFiber fun rest => if rest = restZero then V else LinearIsometryEquiv.refl ℂ _)
  let phaseDiag (p : CtrlBasis m n F Bool (Bool × W × F)) : ℂ :=
    if p.2.2.2.1 && decide (p.2.2.2.2.2 ≠ z p.1.2.1.1) then (-1 : ℂ) else 1
  let phaseGate :
      CtrlState m n F Bool (Bool × W × F) ≃ₗᵢ[ℂ] CtrlState m n F Bool (Bool × W × F) :=
    { toFun := fun ψ => WithLp.toLp 2 fun p => phaseDiag p * ψ.ofLp p
      invFun := fun ψ => WithLp.toLp 2 fun p => phaseDiag p * ψ.ofLp p
      map_add' := fun ψ φ => by ext p; simp [mul_add]
      map_smul' := fun c ψ => by ext p; simp [mul_left_comm]
      left_inv := fun ψ => by
        ext p
        simp only [phaseDiag, ← mul_assoc]
        split_ifs <;> simp
      right_inv := fun ψ => by
        ext p
        simp only [phaseDiag, ← mul_assoc]
        split_ifs <;> simp
      norm_map' := fun ψ => by
        have hsq : ‖WithLp.toLp 2 (fun p => phaseDiag p * ψ.ofLp p)‖ ^ 2 = ‖ψ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [phaseDiag, norm_mul]
          split_ifs <;> simp
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  { init := embed ψ₀
    norm_init := by
      have hsq : ‖embed ψ₀‖ ^ 2 = ‖ψ₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          ← Equiv.sum_comp (phaseEquiv m n F W).symm, Fintype.sum_prod_type]
        simp only [embed, Equiv.apply_symm_apply]
        rw [Finset.sum_eq_single restZero]
        · simp
        · intro rest _ hne
          simp [hne]
        · intro h; exact absurd (mem_univ _) h
      have hnorm : ‖embed ψ₀‖ = ‖ψ₀‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      rw [hnorm, hψ₀]
    steps := fun idx =>
      if hT : T = 0 then
        (liftU (linIsoToEquiv (U 0))).trans (permUnitary (acceptFlipPerm S))
      else if h0 : idx.val = 0 then
        liftU (linIsoToEquiv (U 0))
      else if hend : idx.val = 4 * n * T then
        ((permUnitary (setColPerm ⟨n - 1, by omega⟩)).symm.trans
          (liftU (linIsoToEquiv (U T)))).trans (permUnitary (acceptFlipPerm S))
      else
        let r := idx.val % (4 * n)
        let q := idx.val / (4 * n)
        if hr0 : r = 0 then
          (permUnitary (setColPerm ⟨n - 1, by omega⟩)).symm.trans (liftU (linIsoToEquiv (U q)))
        else if hodd : r % 2 = 1 then
          let s := r / 2
          if hsn : s < n then
            permUnitary (accAddPerm v ⟨s, hsn⟩)
          else
            permUnitary (accSubPerm v ⟨s - n, by
              have h4n : 0 < 4 * n := by omega
              have hrlt : r < 4 * n := Nat.mod_lt _ h4n
              omega⟩)
        else
          let s := r / 2
          if hsn : s < n then
            (permUnitary (setColPerm ⟨s - 1, by omega⟩)).symm.trans
              (permUnitary (setColPerm ⟨s, hsn⟩))
          else if hseq : s = n then
            (permUnitary (setColPerm ⟨n - 1, by omega⟩)).symm.trans phaseGate
          else
            (permUnitary (setColPerm ⟨s - n - 1, by
              have h4n : 0 < 4 * n := by omega
              have hrlt : r < 4 * n := Nat.mod_lt _ h4n
              omega⟩)).symm.trans
              (permUnitary (setColPerm ⟨s - n, by
                have h4n : 0 < 4 * n := by omega
                have hrlt : r < 4 * n := Nat.mod_lt _ h4n
                omega⟩)) }

private noncomputable def embedCol {m n : ℕ} {F W : Type} [Zero F] [DecidableEq F] [NeZero n]
    (c : Fin n) (a : Fin m → F) (φ : State m W) :
    CtrlState m n F Bool (Bool × W × F) :=
  WithLp.toLp 2 fun b =>
    if b.1.1 = true ∧ b.1.2.1.2 = c ∧ b.1.2.2 = 0 ∧
        b.2.1 = ⟨false, 0, 0⟩ ∧ b.2.2.1 = true ∧ b.2.2.2.2.2 = a b.1.2.1.1 then
      φ.ofLp ⟨b.1.2.1.1, b.2.2.2.1, b.2.2.2.2.1⟩
    else 0

private noncomputable def embedColZm {m n : ℕ} {F W : Type} [Zero F] [DecidableEq F] [NeZero n]
    (M : Matrix (Fin m) (Fin n) F) (c : Fin n) (a : Fin m → F) (φ : State m W) :
    CtrlState m n F Bool (Bool × W × F) :=
  WithLp.toLp 2 fun b =>
    if b.1.1 = true ∧ b.1.2.1.2 = c ∧ b.1.2.2 = M b.1.2.1.1 c ∧
        b.2.1 = ⟨false, 0, 0⟩ ∧ b.2.2.1 = true ∧ b.2.2.2.2.2 = a b.1.2.1.1 then
      φ.ofLp ⟨b.1.2.1.1, b.2.2.2.1, b.2.2.2.2.1⟩
    else 0

private def partialDot {m n : ℕ} {F : Type} [CommRing F]
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (s : ℕ) (i : Fin m) : F :=
  ∑ t : Fin n, if t.val < s then M i t * v t else 0

private theorem partialDot_zero {m n : ℕ} {F : Type} [CommRing F]
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    partialDot M v 0 = fun _ => 0 := by
  ext i; simp [partialDot]

private theorem partialDot_succ {m n : ℕ} {F : Type} [CommRing F]
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (s : ℕ) (hs : s < n) (i : Fin m) :
    partialDot M v (s + 1) i = partialDot M v s i + M i ⟨s, hs⟩ * v ⟨s, hs⟩ := by
  simp only [partialDot]
  have hsplit : ∀ t : Fin n,
      (if t.val < s + 1 then M i t * v t else 0) =
      (if t.val < s then M i t * v t else 0) + (if t = ⟨s, hs⟩ then M i t * v t else 0) := by
    intro t
    by_cases h1 : t.val < s
    · have hne : t ≠ ⟨s, hs⟩ := fun h => by subst h; exact lt_irrefl _ h1
      have h2 : t.val < s + 1 := by omega
      simp [h1, h2, hne]
    · by_cases h2 : t = ⟨s, hs⟩
      · subst h2; simp
      · have h3 : ¬ (t.val < s + 1) := by
          intro hlt; apply h2; ext; dsimp; omega
        simp [h1, h2, h3]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp

private theorem partialDot_n {m n : ℕ} {F : Type} [CommRing F]
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (i : Fin m) :
    partialDot M v n i = (M *ᵥ v) i := by
  simp only [partialDot, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [t.isLt]

private theorem compilePhaseQueryAlg_liftU {m n : ℕ} {F W : Type}
    [CommRing F] [Fintype F] [DecidableEq F] [Fintype W] [NeZero n]
    (V : State m W ≃ₗᵢ[ℂ] State m W) (φ : State m W) :
    let restZero : Bool × Fin n × F × (Bool × Fin n × F) × Bool × F :=
      ⟨true, 0, 0, ⟨false, 0, 0⟩, true, 0⟩
    conjEquiv (phaseEquiv m n F W)
      (liftFiber fun rest => if rest = restZero then V else LinearIsometryEquiv.refl ℂ _)
      (embedCol 0 (fun _ => 0) φ) =
    embedCol 0 (fun _ => 0) (V φ) := by
  intro restZero
  have hembed : ∀ ψ : State m W,
      (WithLp.toLp 2 fun b : CtrlBasis m n F Bool (Bool × W × F) =>
        if (phaseEquiv m n F W b).1 = restZero then ψ.ofLp (phaseEquiv m n F W b).2 else 0) =
      embedCol 0 (fun _ => 0) ψ := fun ψ => by
    ext ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, ⟨b, w, acc⟩⟩
    simp only [embedCol, phaseEquiv, restZero, Equiv.coe_fn_mk, Prod.mk.injEq]
  rw [← hembed φ, ← hembed (V φ)]
  let _ : DecidableEq (Bool × Fin n × F × (Bool × Fin n × F) × Bool × F) := Classical.decEq _
  convert conjEquiv_liftFiber_embed (phaseEquiv m n F W) restZero V φ

private theorem compilePhaseQueryAlg_matFwd {m n : ℕ} {F W : Type}
    [CommRing F] [Fintype F] [DecidableEq F] [Fintype W] [NeZero n]
    (M : Matrix (Fin m) (Fin n) F) (v_oracle : Fin n → F)
    (c : Fin n) (a : Fin m → F) (φ : State m W) :
    ctrlOracleUnitary MvMOracleOp.matFwd M v_oracle (embedCol c a φ) =
      embedColZm M c a φ := by
  ext ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, ⟨b, w, acc⟩⟩
  simp only [ctrlOracleUnitary_apply, ctrlOraclePerm_symm_matFwd, embedCol, embedColZm]
  cases cm
  · simp
  · simp only [true_and]
    by_cases hjc : j = c
    · subst hjc
      have hiff : (zm - M i j = 0) ↔ (zm = M i j) := sub_eq_zero
      simp [hiff]
    · simp [hjc]

private theorem compilePhaseQueryAlg_matInv {m n : ℕ} {F W : Type}
    [CommRing F] [Fintype F] [DecidableEq F] [Fintype W] [NeZero n]
    (M : Matrix (Fin m) (Fin n) F) (v_oracle : Fin n → F)
    (c : Fin n) (a : Fin m → F) (φ : State m W) :
    ctrlOracleUnitary MvMOracleOp.matInv M v_oracle (embedColZm M c a φ) =
      embedCol c a φ := by
  ext ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, ⟨b, w, acc⟩⟩
  simp only [ctrlOracleUnitary_apply, ctrlOraclePerm_symm_matInv, embedCol, embedColZm]
  cases cm
  · simp
  · simp only [true_and]
    by_cases hjc : j = c
    · subst hjc
      have hiff : (zm + M i j = M i j) ↔ (zm = 0) := add_eq_right
      simp [hiff]
    · simp [hjc]

private theorem compilePhaseQueryAlg_setCol {m n : ℕ} {F W : Type}
    [Zero F] [Fintype F] [DecidableEq F] [Fintype W] [NeZero n]
    (c₁ c₂ : Fin n) (a : Fin m → F) (φ : State m W) :
    permUnitary (setColPerm c₂) (embedCol c₁ a φ) = embedCol (c₁ + c₂) a φ := by
  ext ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, ⟨b, w, acc⟩⟩
  simp only [permUnitary_apply, setColPerm, Equiv.coe_fn_symm_mk, embedCol]
  have hiff : (j - c₂ = c₁) ↔ (j = c₁ + c₂) := sub_eq_iff_eq_add
  simp only [hiff]

private theorem compilePhaseQueryAlg_setColSymm {m n : ℕ} {F W : Type}
    [Zero F] [Fintype F] [DecidableEq F] [Fintype W] [NeZero n]
    (c : Fin n) (a : Fin m → F) (φ : State m W) :
    (permUnitary (setColPerm c)).symm (embedCol c a φ) = embedCol 0 a φ := by
  ext ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, ⟨b, w, acc⟩⟩
  simp only [permUnitary_symm_ofLp, setColPerm, Equiv.coe_fn_mk, embedCol]
  have hiff : (j + c = c) ↔ (j = 0) := add_eq_right
  simp only [hiff]

private theorem compilePhaseQueryAlg_accAdd {m n : ℕ} {F W : Type}
    [CommRing F] [Fintype F] [DecidableEq F] [Fintype W] [NeZero n]
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F)
    (c : Fin n) (a : Fin m → F) (φ : State m W) :
    permUnitary (accAddPerm v c) (embedColZm M c a φ) =
      embedColZm M c (fun i => a i + M i c * v c) φ := by
  ext ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, ⟨b, w, acc⟩⟩
  simp only [permUnitary_apply, accAddPerm, Equiv.coe_fn_symm_mk, embedColZm]
  by_cases h1 : cm = true ∧ j = c ∧ zm = M i c ∧ vc = ⟨false, 0, 0⟩ ∧ out = true
  · rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hiff : (acc - M i j * v j = a i) ↔ (acc = a i + M i j * v j) := sub_eq_iff_eq_add
    simp only [hiff]
  · have hL : ¬ (cm = true ∧ j = c ∧ zm = M i c ∧ vc = ⟨false, 0, 0⟩ ∧ out = true ∧
        acc - zm * v c = a i) := fun h => h1 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
    have hR : ¬ (cm = true ∧ j = c ∧ zm = M i c ∧ vc = ⟨false, 0, 0⟩ ∧ out = true ∧
        acc = a i + M i c * v c) := fun h => h1 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
    simp only [hL, hR, ↓reduceIte]

private theorem compilePhaseQueryAlg_accSub {m n : ℕ} {F W : Type}
    [CommRing F] [Fintype F] [DecidableEq F] [Fintype W] [NeZero n]
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F)
    (c : Fin n) (a : Fin m → F) (φ : State m W) :
    permUnitary (accSubPerm v c) (embedColZm M c a φ) =
      embedColZm M c (fun i => a i - M i c * v c) φ := by
  ext ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, ⟨b, w, acc⟩⟩
  simp only [permUnitary_apply, accSubPerm, Equiv.coe_fn_symm_mk, embedColZm]
  by_cases h1 : cm = true ∧ j = c ∧ zm = M i c ∧ vc = ⟨false, 0, 0⟩ ∧ out = true
  · rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hiff : (acc + M i j * v j = a i) ↔ (acc = a i - M i j * v j) := eq_sub_iff_add_eq.symm
    simp only [hiff]
  · have hL : ¬ (cm = true ∧ j = c ∧ zm = M i c ∧ vc = ⟨false, 0, 0⟩ ∧ out = true ∧
        acc + zm * v c = a i) := fun h => h1 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
    have hR : ¬ (cm = true ∧ j = c ∧ zm = M i c ∧ vc = ⟨false, 0, 0⟩ ∧ out = true ∧
        acc = a i - M i c * v c) := fun h => h1 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
    simp only [hL, hR, ↓reduceIte]

private theorem compilePhaseQueryAlg_readout {m n : ℕ} {F W : Type}
    [Zero F] [Fintype F] [DecidableEq F] [Fintype W] [DecidableEq W] [NeZero n]
    (S : Finset (Fin m × Bool × W)) (φ : State m W) (hφ : ‖φ‖ = 1) :
    let ψ : CtrlState m n F Bool (Bool × W × F) :=
      permUnitary (acceptFlipPerm S) (embedCol 0 (fun _ => 0) φ)
    (∑ p : CtrlBasis m n F Bool (Bool × W × F),
        if p.2.2.1 = false then ‖ψ.ofLp p‖ ^ 2 else 0) = measureProb φ S ∧
    (∑ p : CtrlBasis m n F Bool (Bool × W × F),
        if p.2.2.1 = true then ‖ψ.ofLp p‖ ^ 2 else 0) = 1 - measureProb φ S := by
  intro ψ
  have hψ : ∀ p : CtrlBasis m n F Bool (Bool × W × F),
      ψ.ofLp p =
        if p.1.1 = true ∧ p.1.2.1.2 = 0 ∧ p.1.2.2 = 0 ∧
            p.2.1 = ⟨false, 0, 0⟩ ∧
            (p.2.2.1 = false ↔ (p.1.2.1.1, p.2.2.2.1, p.2.2.2.2.1) ∈ S) ∧
            p.2.2.2.2.2 = 0 then
          φ.ofLp ⟨p.1.2.1.1, p.2.2.2.1, p.2.2.2.2.1⟩
        else 0 := fun ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, ⟨b, w, acc⟩⟩ => by
    simp only [ψ, permUnitary_apply, acceptFlipPerm, Equiv.coe_fn_symm_mk, embedCol]
    by_cases hmem : (i, b, w) ∈ S <;> cases out <;> simp [hmem]
  have hsum : ∀ bOut : Bool,
      (∑ p : CtrlBasis m n F Bool (Bool × W × F),
        if p.2.2.1 = bOut then ‖ψ.ofLp p‖ ^ 2 else 0) =
      ∑ q : Fin m × Bool × W,
        if (!decide (q ∈ S)) = bOut then ‖φ.ofLp q‖ ^ 2 else 0 := by
    intro bOut
    rw [← Equiv.sum_comp (phaseEquiv m n F W).symm, Fintype.sum_prod_type]
    have hinner : ∀ rest : Bool × Fin n × F × (Bool × Fin n × F) × Bool × F,
        (∑ q : Fin m × Bool × W,
          if ((phaseEquiv m n F W).symm (rest, q)).2.2.1 = bOut then
            ‖ψ.ofLp ((phaseEquiv m n F W).symm (rest, q))‖ ^ 2 else 0) =
        if rest = ⟨true, 0, 0, ⟨false, 0, 0⟩, bOut, 0⟩ then
          ∑ q : Fin m × Bool × W,
            if (!decide (q ∈ S)) = bOut then ‖φ.ofLp q‖ ^ 2 else 0
        else 0 := by
      intro ⟨cm, j, zm, vc, out, acc⟩
      have heval : ∀ (i : Fin m) (b : Bool) (w : W),
          (phaseEquiv m n F W).symm (⟨cm, j, zm, vc, out, acc⟩, ⟨i, b, w⟩) =
            ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, ⟨b, w, acc⟩⟩ := fun _ _ _ => rfl
      by_cases hrest : (⟨cm, j, zm, vc, out, acc⟩ :
          Bool × Fin n × F × (Bool × Fin n × F) × Bool × F) =
          ⟨true, 0, 0, ⟨false, 0, 0⟩, bOut, 0⟩
      · simp only [Prod.mk.injEq] at hrest
        rcases hrest with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun ⟨i, b, w⟩ _ => ?_
        rw [heval, hψ]
        by_cases hmem : (i, b, w) ∈ S <;> cases out <;> simp [hmem]
      · simp only [hrest, ↓reduceIte]
        refine Finset.sum_eq_zero fun ⟨i, b, w⟩ _ => ?_
        rw [heval, hψ]
        by_cases hout : out = bOut
        · subst hout
          have hnot : ¬ (cm = true ∧ j = 0 ∧ zm = 0 ∧ vc = ⟨false, 0, 0⟩ ∧
              (out = false ↔ (i, b, w) ∈ S) ∧ acc = 0) := by
            rintro ⟨rfl, rfl, rfl, rfl, _, rfl⟩
            exact hrest rfl
          simp [hnot]
        · simp [hout]
    simp_rw [hinner]
    simp
  constructor
  · rw [hsum false, measureProb, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q
    by_cases hq : q ∈ S <;> simp [hq]
  · rw [hsum true]
    have hcompl := measureProb_compl φ S
    rw [hφ, one_pow] at hcompl
    rw [← hcompl, measureProb, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q
    by_cases hq : q ∈ S <;> simp [hq]

private theorem compilePhaseQueryAlg_fwd {m n : ℕ} {F W : Type}
    [CommRing F] [Fintype F] [DecidableEq F] [Fintype W] [DecidableEq W]
    (hm : 0 < m) (hn : 0 < n) (v : Fin n → F) (z : Fin m → F)
    (T : ℕ) (hT : T ≠ 0) (U : ℕ → State m W →ₗᵢ[ℂ] State m W)
    (ψ₀ : State m W) (hψ₀ : ‖ψ₀‖ = 1) (S : Finset (Fin m × Bool × W))
    (M : Matrix (Fin m) (Fin n) F) (v_oracle : Fin n → F)
    (q : ℕ) (hq : q < T) :
    let _ : NeZero n := ⟨hn.ne'⟩
    let x : Fin m → Bool := fun i => decide ((M *ᵥ v) i ≠ z i)
    (compilePhaseQueryAlg hm hn v z T U ψ₀ hψ₀ S).evalPrefix M v_oracle (4 * n * q)
        (by rw [mvpvOps_length]; nlinarith) =
      embedCol 0 (fun _ => 0) (run U ψ₀ x q) →
    (compilePhaseQueryAlg hm hn v z T U ψ₀ hψ₀ S).evalPrefix M v_oracle (4 * n * q + 2 * n)
        (by rw [mvpvOps_length]; nlinarith) =
      embedCol 0 (fun i => (M *ᵥ v) i) (phaseOracle x (run U ψ₀ x q)) := by
  intro _ x hstart
  have hfwd : ∀ s (hs : s ≤ n),
      (compilePhaseQueryAlg hm hn v z T U ψ₀ hψ₀ S).evalPrefix M v_oracle (4 * n * q + 2 * s)
          (by rw [mvpvOps_length]; nlinarith) =
        if hlt : s < n then
          embedCol ⟨s, hlt⟩ (partialDot M v s) (run U ψ₀ x q)
        else
          embedCol 0 (fun i => (M *ᵥ v) i) (phaseOracle x (run U ψ₀ x q)) := by
    intro s hs
    induction s with
    | zero =>
      simp only [hn, ↓reduceDIte, partialDot_zero]
      rw [CtrlCircuit.evalPrefix_congr _ M v_oracle (Nat.add_zero (4 * n * q))
        (by rw [mvpvOps_length]; nlinarith) (by rw [mvpvOps_length]; nlinarith)]
      exact hstart
    | succ s ih =>
      have hlt_s : s < n := hs
      have hprev := ih (Nat.le_of_succ_le hs)
      simp only [hlt_s, ↓reduceDIte] at hprev
      have hk1_lt : 4 * n * q + 2 * s < (mvpvOps n T).length := by
        rw [mvpvOps_length]; nlinarith
      have hget1 : (mvpvOps n T).get ⟨4 * n * q + 2 * s, hk1_lt⟩ = MvMOracleOp.matFwd := by
        simp only [mvpvOps, List.getElem_ofFn, List.get_eq_getElem]
        have h2 : 4 * n * q + 2 * s = 2 * (2 * n * q + s) := by ring
        have heven : (4 * n * q + 2 * s) % 2 = 0 := by omega
        simp [heven]
      have hstep1 :
          (compilePhaseQueryAlg hm hn v z T U ψ₀ hψ₀ S).evalPrefix M v_oracle
            (4 * n * q + 2 * s + 1) (by rw [mvpvOps_length]; nlinarith) =
          embedColZm M ⟨s, hlt_s⟩ (partialDot M v (s + 1)) (run U ψ₀ x q) := by
        rw [CtrlCircuit.evalPrefix_succ, hprev, hget1, compilePhaseQueryAlg_matFwd]
        have hne0 : 4 * n * q + 2 * s + 1 ≠ 0 := by omega
        have hneEnd : 4 * n * q + 2 * s + 1 ≠ 4 * n * T := by nlinarith
        have hmod : (4 * n * q + 2 * s + 1) % (4 * n) = 2 * s + 1 := by
          rw [show 4 * n * q + 2 * s + 1 = 4 * n * q + (2 * s + 1) by omega,
            Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hrne0 : (4 * n * q + 2 * s + 1) % (4 * n) ≠ 0 := by omega
        have hrodd : (4 * n * q + 2 * s + 1) % (4 * n) % 2 = 1 := by omega
        have hrdiv : (4 * n * q + 2 * s + 1) % (4 * n) / 2 = s := by omega
        simp only [compilePhaseQueryAlg, hT, hne0, hneEnd, hrne0, hrodd, ↓reduceDIte]
        have hcond : (4 * n * q + 2 * s + 1) % (4 * n) / 2 < n := by omega
        simp only [hcond, ↓reduceDIte]
        have hfin : (⟨(4 * n * q + 2 * s + 1) % (4 * n) / 2, hcond⟩ : Fin n) = ⟨s, hlt_s⟩ :=
          Fin.ext hrdiv
        rw [hfin, compilePhaseQueryAlg_accAdd]
        have hpd : (fun i => partialDot M v s i + M i ⟨s, hlt_s⟩ * v ⟨s, hlt_s⟩) =
            partialDot M v (s + 1) := by
          funext i; exact (partialDot_succ M v s hlt_s i).symm
        rw [hpd]
      have hk2_eq : 4 * n * q + 2 * (s + 1) = (4 * n * q + 2 * s + 1) + 1 := by omega
      rw [CtrlCircuit.evalPrefix_congr _ M v_oracle hk2_eq
          (by rw [mvpvOps_length]; nlinarith) (by rw [mvpvOps_length]; nlinarith),
        CtrlCircuit.evalPrefix_succ, hstep1]
      have hget2 : (mvpvOps n T).get ⟨4 * n * q + 2 * s + 1, by
          rw [mvpvOps_length]; nlinarith⟩ = MvMOracleOp.matInv := by
        simp only [mvpvOps, List.getElem_ofFn, List.get_eq_getElem]
        have h2 : 4 * n * q + 2 * s + 1 = 2 * (2 * n * q + s) + 1 := by ring
        have hodd : ¬ ((4 * n * q + 2 * s + 1) % 2 = 0) := by omega
        simp [hodd]
      rw [hget2, compilePhaseQueryAlg_matInv]
      have hne0 : 4 * n * q + 2 * s + 1 + 1 ≠ 0 := by omega
      have hneEnd : 4 * n * q + 2 * s + 1 + 1 ≠ 4 * n * T := by nlinarith
      have hmod : (4 * n * q + 2 * s + 1 + 1) % (4 * n) = 2 * (s + 1) := by
        have : 4 * n * q + 2 * s + 1 + 1 = 4 * n * q + 2 * (s + 1) := by omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hrne0 : (4 * n * q + 2 * s + 1 + 1) % (4 * n) ≠ 0 := by omega
      have hreven : ¬ ((4 * n * q + 2 * s + 1 + 1) % (4 * n) % 2 = 1) := by omega
      have hrdiv : (4 * n * q + 2 * s + 1 + 1) % (4 * n) / 2 = s + 1 := by omega
      simp only [compilePhaseQueryAlg, hT, hne0, hneEnd, hrne0, hreven, ↓reduceDIte]
      by_cases hlt1 : s + 1 < n
      · have hcond : (4 * n * q + 2 * s + 1 + 1) % (4 * n) / 2 < n := by omega
        simp only [hlt1, hcond, ↓reduceDIte, LinearIsometryEquiv.trans_apply]
        have hfin1 : (⟨(4 * n * q + 2 * s + 1 + 1) % (4 * n) / 2 - 1, by omega⟩ : Fin n) =
            ⟨s, hlt_s⟩ := Fin.ext (by dsimp; omega)
        have hfin2 : (⟨(4 * n * q + 2 * s + 1 + 1) % (4 * n) / 2, hcond⟩ : Fin n) =
            ⟨s + 1, hlt1⟩ := Fin.ext hrdiv
        rw [hfin1, hfin2, compilePhaseQueryAlg_setColSymm, compilePhaseQueryAlg_setCol, zero_add]
      · have hseq : s + 1 = n := by omega
        have hcond : (4 * n * q + 2 * s + 1 + 1) % (4 * n) / 2 = n := by omega
        simp only [hlt1, hcond, lt_irrefl, ↓reduceDIte, LinearIsometryEquiv.trans_apply]
        have hfin1 : (⟨n - 1, by omega⟩ : Fin n) = ⟨s, hlt_s⟩ := Fin.ext (by dsimp; omega)
        rw [hfin1, compilePhaseQueryAlg_setColSymm]
        ext ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, ⟨b, w, acc⟩⟩
        simp only [LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk, embedCol, phaseOracle_apply, x]
        have hdot : partialDot M v (s + 1) i = (M *ᵥ v) i := by
          rw [hseq]; exact partialDot_n M v i
        rw [hdot]
        by_cases hcondb : cm = true ∧ j = 0 ∧ zm = 0 ∧ vc = ⟨false, 0, 0⟩ ∧
            out = true ∧ acc = (M *ᵥ v) i
        · rcases hcondb with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          simp
        · simp [hcondb]
  simpa using hfwd n le_rfl

private theorem compilePhaseQueryAlg_bwd {m n : ℕ} {F W : Type}
    [CommRing F] [Fintype F] [DecidableEq F] [Fintype W] [DecidableEq W]
    (hm : 0 < m) (hn : 0 < n) (v : Fin n → F) (z : Fin m → F)
    (T : ℕ) (hT : T ≠ 0) (U : ℕ → State m W →ₗᵢ[ℂ] State m W)
    (ψ₀ : State m W) (hψ₀ : ‖ψ₀‖ = 1) (S : Finset (Fin m × Bool × W))
    (M : Matrix (Fin m) (Fin n) F) (v_oracle : Fin n → F)
    (q : ℕ) (hq : q < T) :
    let _ : NeZero n := ⟨hn.ne'⟩
    let x : Fin m → Bool := fun i => decide ((M *ᵥ v) i ≠ z i)
    (compilePhaseQueryAlg hm hn v z T U ψ₀ hψ₀ S).evalPrefix M v_oracle (4 * n * q + 2 * n)
        (by rw [mvpvOps_length]; nlinarith) =
      embedCol 0 (fun i => (M *ᵥ v) i) (phaseOracle x (run U ψ₀ x q)) →
    (compilePhaseQueryAlg hm hn v z T U ψ₀ hψ₀ S).evalPrefix M v_oracle (4 * n * (q + 1))
        (by rw [mvpvOps_length]; nlinarith) =
      if q + 1 < T then
        embedCol 0 (fun _ => 0) (run U ψ₀ x (q + 1))
      else
        permUnitary (acceptFlipPerm S) (embedCol 0 (fun _ => 0) (run U ψ₀ x (q + 1))) := by
  intro _ x hmid
  set φ : State m W := phaseOracle x (run U ψ₀ x q)
  have hbwd : ∀ s (hs : s ≤ n),
      (compilePhaseQueryAlg hm hn v z T U ψ₀ hψ₀ S).evalPrefix M v_oracle
          (4 * n * q + 2 * n + 2 * s) (by rw [mvpvOps_length]; nlinarith) =
        if hlt : s < n then
          embedCol ⟨s, hlt⟩ (fun i => (M *ᵥ v) i - partialDot M v s i) φ
        else if q + 1 < T then
          embedCol 0 (fun _ => 0) (run U ψ₀ x (q + 1))
        else
          permUnitary (acceptFlipPerm S) (embedCol 0 (fun _ => 0) (run U ψ₀ x (q + 1))) := by
    intro s hs
    induction s with
    | zero =>
      simp only [hn, ↓reduceDIte, partialDot_zero, sub_zero]
      rw [CtrlCircuit.evalPrefix_congr _ M v_oracle (Nat.add_zero (4 * n * q + 2 * n))
        (by rw [mvpvOps_length]; nlinarith) (by rw [mvpvOps_length]; nlinarith)]
      exact hmid
    | succ s ih =>
      have hlt_s : s < n := hs
      have hprev := ih (Nat.le_of_succ_le hs)
      simp only [hlt_s, ↓reduceDIte] at hprev
      have hk1_lt : 4 * n * q + 2 * n + 2 * s < (mvpvOps n T).length := by
        rw [mvpvOps_length]; nlinarith
      have hget1 : (mvpvOps n T).get ⟨4 * n * q + 2 * n + 2 * s, hk1_lt⟩ =
          MvMOracleOp.matFwd := by
        simp only [mvpvOps, List.getElem_ofFn, List.get_eq_getElem]
        have h2 : 4 * n * q + 2 * n + 2 * s = 2 * (2 * n * q + n + s) := by ring
        have heven : (4 * n * q + 2 * n + 2 * s) % 2 = 0 := by omega
        simp [heven]
      have hstep1 :
          (compilePhaseQueryAlg hm hn v z T U ψ₀ hψ₀ S).evalPrefix M v_oracle
            (4 * n * q + 2 * n + 2 * s + 1) (by rw [mvpvOps_length]; nlinarith) =
          embedColZm M ⟨s, hlt_s⟩ (fun i => (M *ᵥ v) i - partialDot M v (s + 1) i) φ := by
        rw [CtrlCircuit.evalPrefix_succ, hprev, hget1, compilePhaseQueryAlg_matFwd]
        have hne0 : 4 * n * q + 2 * n + 2 * s + 1 ≠ 0 := by omega
        have hneEnd : 4 * n * q + 2 * n + 2 * s + 1 ≠ 4 * n * T := by nlinarith
        have hmod : (4 * n * q + 2 * n + 2 * s + 1) % (4 * n) = 2 * n + 2 * s + 1 := by
          have : 4 * n * q + 2 * n + 2 * s + 1 = 4 * n * q + (2 * n + 2 * s + 1) := by omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hrne0 : (4 * n * q + 2 * n + 2 * s + 1) % (4 * n) ≠ 0 := by omega
        have hrodd : (4 * n * q + 2 * n + 2 * s + 1) % (4 * n) % 2 = 1 := by omega
        have hrdiv : (4 * n * q + 2 * n + 2 * s + 1) % (4 * n) / 2 = n + s := by omega
        have hnotlt : ¬ ((4 * n * q + 2 * n + 2 * s + 1) % (4 * n) / 2 < n) := by omega
        simp only [compilePhaseQueryAlg, hT, hne0, hneEnd, hrne0, hrodd, hnotlt, ↓reduceDIte]
        have hfin : (⟨(4 * n * q + 2 * n + 2 * s + 1) % (4 * n) / 2 - n, by omega⟩ : Fin n) =
            ⟨s, hlt_s⟩ := Fin.ext (by dsimp; omega)
        rw [hfin, compilePhaseQueryAlg_accSub]
        have hpd : (fun i => (M *ᵥ v) i - partialDot M v s i - M i ⟨s, hlt_s⟩ * v ⟨s, hlt_s⟩) =
            fun i => (M *ᵥ v) i - partialDot M v (s + 1) i := by
          funext i; rw [partialDot_succ M v s hlt_s i]; ring
        rw [hpd]
      have hk2_eq : 4 * n * q + 2 * n + 2 * (s + 1) =
          (4 * n * q + 2 * n + 2 * s + 1) + 1 := by omega
      rw [CtrlCircuit.evalPrefix_congr _ M v_oracle hk2_eq
          (by rw [mvpvOps_length]; nlinarith) (by rw [mvpvOps_length]; nlinarith),
        CtrlCircuit.evalPrefix_succ, hstep1]
      have hget2 : (mvpvOps n T).get ⟨4 * n * q + 2 * n + 2 * s + 1, by
          rw [mvpvOps_length]; nlinarith⟩ = MvMOracleOp.matInv := by
        simp only [mvpvOps, List.getElem_ofFn, List.get_eq_getElem]
        have h2 : 4 * n * q + 2 * n + 2 * s + 1 = 2 * (2 * n * q + n + s) + 1 := by ring
        have hodd : ¬ ((4 * n * q + 2 * n + 2 * s + 1) % 2 = 0) := by omega
        simp [hodd]
      rw [hget2, compilePhaseQueryAlg_matInv]
      have hne0 : 4 * n * q + 2 * n + 2 * s + 1 + 1 ≠ 0 := by omega
      by_cases hlt1 : s + 1 < n
      · have hneEnd : 4 * n * q + 2 * n + 2 * s + 1 + 1 ≠ 4 * n * T := by nlinarith
        have hmod : (4 * n * q + 2 * n + 2 * s + 1 + 1) % (4 * n) =
            2 * n + 2 * (s + 1) := by
          have : 4 * n * q + 2 * n + 2 * s + 1 + 1 =
              4 * n * q + (2 * n + 2 * (s + 1)) := by omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hrne0 : (4 * n * q + 2 * n + 2 * s + 1 + 1) % (4 * n) ≠ 0 := by omega
        have hreven : ¬ ((4 * n * q + 2 * n + 2 * s + 1 + 1) % (4 * n) % 2 = 1) := by omega
        have hrdiv : (4 * n * q + 2 * n + 2 * s + 1 + 1) % (4 * n) / 2 =
            n + (s + 1) := by omega
        have hnotlt : ¬ ((4 * n * q + 2 * n + 2 * s + 1 + 1) % (4 * n) / 2 < n) := by omega
        have hnotEq : ¬ ((4 * n * q + 2 * n + 2 * s + 1 + 1) % (4 * n) / 2 = n) := by omega
        simp only [compilePhaseQueryAlg, hT, hne0, hneEnd, hrne0, hreven, hnotlt, hnotEq,
          hlt1, ↓reduceDIte, LinearIsometryEquiv.trans_apply]
        have hfin1 : (⟨(4 * n * q + 2 * n + 2 * s + 1 + 1) % (4 * n) / 2 - n - 1,
            by omega⟩ : Fin n) = ⟨s, hlt_s⟩ := Fin.ext (by dsimp; omega)
        have hfin2 : (⟨(4 * n * q + 2 * n + 2 * s + 1 + 1) % (4 * n) / 2 - n,
            by omega⟩ : Fin n) = ⟨s + 1, hlt1⟩ := Fin.ext (by dsimp; omega)
        rw [hfin1, hfin2, compilePhaseQueryAlg_setColSymm, compilePhaseQueryAlg_setCol, zero_add]
      · have hseq : s + 1 = n := by omega
        have hsub0 : (fun i => (M *ᵥ v) i - partialDot M v (s + 1) i) = fun _ => 0 := by
          funext i; rw [hseq, partialDot_n M v i, sub_self]
        have hfin1 : (⟨n - 1, by omega⟩ : Fin n) = ⟨s, hlt_s⟩ := Fin.ext (by dsimp; omega)
        have hkeq : 4 * n * q + 2 * n + 2 * s + 1 + 1 = 4 * n * (q + 1) := by nlinarith
        by_cases hq1 : q + 1 < T
        · have hneEnd : 4 * n * q + 2 * n + 2 * s + 1 + 1 ≠ 4 * n * T := by nlinarith
          have hmod0 : (4 * n * q + 2 * n + 2 * s + 1 + 1) % (4 * n) = 0 := by
            rw [hkeq, Nat.mul_mod_right]
          have hdivq : (4 * n * q + 2 * n + 2 * s + 1 + 1) / (4 * n) = q + 1 := by
            rw [hkeq, Nat.mul_div_right _ (by omega)]
          simp only [compilePhaseQueryAlg, hT, hne0, hneEnd, hmod0, hlt1, hq1, ↓reduceDIte,
            ↓reduceIte, LinearIsometryEquiv.trans_apply]
          rw [hfin1, hdivq, hsub0, compilePhaseQueryAlg_setColSymm, compilePhaseQueryAlg_liftU,
            linIsoToEquiv_apply]; rfl
        · have hqeq : q + 1 = T := by omega
          have hisEnd : 4 * n * q + 2 * n + 2 * s + 1 + 1 = 4 * n * T := by
            rw [hkeq, hqeq]
          have h4nT : 4 * n * T ≠ 0 := by omega
          simp only [compilePhaseQueryAlg, hT, hisEnd, h4nT, hlt1, hq1, ↓reduceDIte,
            ↓reduceIte, LinearIsometryEquiv.trans_apply]
          rw [hfin1, hsub0, compilePhaseQueryAlg_setColSymm, compilePhaseQueryAlg_liftU,
            linIsoToEquiv_apply, ← hqeq]; rfl
  have hfinal := hbwd n le_rfl
  simp only [lt_irrefl, ↓reduceDIte] at hfinal
  rw [CtrlCircuit.evalPrefix_congr _ M v_oracle (show 4 * n * (q + 1) =
    4 * n * q + 2 * n + 2 * n by ring) (by rw [mvpvOps_length]; nlinarith)
    (by rw [mvpvOps_length]; nlinarith)]
  exact hfinal

/-- Exact output probability of `compilePhaseQueryAlg`: `outputProb M v false` equals
`measureProb (run U ψ₀ x T) S` and `outputProb M v true` equals `1 - measureProb (run U ψ₀ x T) S`,
where `x i = decide ((M *ᵥ v) i ≠ z i)`. -/
public theorem compilePhaseQueryAlg_outputProb {m n : ℕ} {F : Type}
    [CommRing F] [Fintype F] [DecidableEq F]
    {W : Type} [Fintype W] [DecidableEq W]
    (hm : 0 < m) (hn : 0 < n) (v : Fin n → F) (z : Fin m → F)
    (T : ℕ) (U : ℕ → State m W →ₗᵢ[ℂ] State m W)
    (ψ₀ : State m W) (hψ₀ : ‖ψ₀‖ = 1) (S : Finset (Fin m × Bool × W))
    (M : Matrix (Fin m) (Fin n) F) (v_oracle : Fin n → F) :
    let x : Fin m → Bool := fun i => decide ((M *ᵥ v) i ≠ z i)
    (compilePhaseQueryAlg hm hn v z T U ψ₀ hψ₀ S).outputProb M v_oracle false =
      measureProb (run U ψ₀ x T) S ∧
    (compilePhaseQueryAlg hm hn v z T U ψ₀ hψ₀ S).outputProb M v_oracle true =
      1 - measureProb (run U ψ₀ x T) S := by
  intro x
  have : NeZero n := ⟨hn.ne'⟩
  have hembed :
      (WithLp.toLp 2 fun b : CtrlBasis m n F Bool (Bool × W × F) =>
        if (phaseEquiv m n F W b).1 = ⟨true, 0, 0, ⟨false, 0, 0⟩, true, 0⟩ then
          ψ₀.ofLp (phaseEquiv m n F W b).2
        else 0) =
      embedCol 0 (fun _ => 0) ψ₀ := by
    ext ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, ⟨b, w, acc⟩⟩
    simp only [embedCol, phaseEquiv, Equiv.coe_fn_mk, Prod.mk.injEq]
  have heval : (compilePhaseQueryAlg hm hn v z T U ψ₀ hψ₀ S).eval M v_oracle =
      permUnitary (acceptFlipPerm S) (embedCol 0 (fun _ => 0) (run U ψ₀ x T)) := by
    by_cases hT : T = 0
    · subst hT
      rw [CtrlCircuit.eval_eq]
      have hlen : (mvpvOps n 0).length = 0 := by simp [mvpvOps]
      rw [CtrlCircuit.evalPrefix_congr _ M v_oracle hlen le_rfl (Nat.zero_le _),
        CtrlCircuit.evalPrefix_zero]
      simp only [compilePhaseQueryAlg, ↓reduceDIte, LinearIsometryEquiv.trans_apply]
      rw [hembed, compilePhaseQueryAlg_liftU, linIsoToEquiv_apply]; rfl
    · have hTpos : 0 < T := Nat.pos_of_ne_zero hT
      have hall : ∀ q (hq : q ≤ T),
          (compilePhaseQueryAlg hm hn v z T U ψ₀ hψ₀ S).evalPrefix M v_oracle (4 * n * q)
              (by rw [mvpvOps_length]; nlinarith) =
            if q < T then
              embedCol 0 (fun _ => 0) (run U ψ₀ x q)
            else
              permUnitary (acceptFlipPerm S) (embedCol 0 (fun _ => 0) (run U ψ₀ x q)) := by
        intro q hq
        induction q with
        | zero =>
          simp only [hTpos, ↓reduceIte]
          rw [CtrlCircuit.evalPrefix_congr _ M v_oracle (Nat.mul_zero (4 * n))
            (by rw [mvpvOps_length]; omega) (Nat.zero_le _), CtrlCircuit.evalPrefix_zero]
          simp only [compilePhaseQueryAlg, hT, ↓reduceDIte]
          rw [hembed, compilePhaseQueryAlg_liftU, linIsoToEquiv_apply]; rfl
        | succ q ih =>
          have hqlt : q < T := hq
          have hprev := ih (Nat.le_of_succ_le hq)
          simp only [hqlt, ↓reduceIte] at hprev
          exact compilePhaseQueryAlg_bwd hm hn v z T hT U ψ₀ hψ₀ S M v_oracle q hqlt
            (compilePhaseQueryAlg_fwd hm hn v z T hT U ψ₀ hψ₀ S M v_oracle q hqlt hprev)
      rw [CtrlCircuit.eval_eq, CtrlCircuit.evalPrefix_congr _ M v_oracle (mvpvOps_length n T)
        le_rfl (by rw [mvpvOps_length])]
      simpa using hall T le_rfl
  have hnorm : ‖run U ψ₀ x T‖ = 1 := by rw [norm_run, hψ₀]
  rw [CtrlCircuit.outputProb_eq, CtrlCircuit.outputProb_eq, heval]
  exact compilePhaseQueryAlg_readout S (run U ψ₀ x T) hnorm

end PhaseOracleCompiler

/-! ### Single-Stage and Repeated Matrix-Vector Product Verification -/

section MvPVStages

variable {m n : ℕ} {F : Type} [CommRing F] [Fintype F] [DecidableEq F]

/-- Workspace type of `Cslib.Quantum.orSearch m`. -/
public abbrev MvpvSearchWork (m : ℕ) : Type :=
  (Unit × Fin (orRange m)) × QueryBasis m (Unit × Fin (orRange m))

/-- Single-stage controlled quantum verifier for `M *ᵥ v = z` when `v` is known classically.
Instantiates `compilePhaseQueryAlg` with `Cslib.Quantum.orSearch m`, using
`4 * n * (orRange m + orRange m) = 8 * n * orRange m ≤ 32 * n * (√m + 1)` matrix queries
and `0` vector queries. -/
public noncomputable def mvpvStageCircuit (hm : 0 < m) (hn : 0 < n)
    (v : Fin n → F) (z : Fin m → F) :
    CtrlCircuit m n F Bool (Bool × MvpvSearchWork m × F)
      (mvpvOps n (orRange m + orRange m)) :=
  compilePhaseQueryAlg hm hn v z (orRange m + orRange m)
    (orSearch m) (orSearchInit m) (norm_orSearchInit hm) (orAccept m)

public theorem mvpvStageCircuit_matrixQueries_le (hm : 0 < m) (n : ℕ) :
    ((mvpvOps n (orRange m + orRange m)).countP MvMOracleOp.isMatrix : ℝ) ≤
      32 * (n : ℝ) * (Real.sqrt m + 1) := by
  rw [mvpvOps_countP_isMatrix]
  have hspec := (orSearch_spec hm).2.1
  have hcast : ((4 * n * (orRange m + orRange m) : ℕ) : ℝ) =
      4 * (n : ℝ) * ((orRange m + orRange m : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Zero false negatives: if `M *ᵥ v = z`, `mvpvStageCircuit` accepts with probability `1`. -/
public theorem mvpvStageCircuit_true_of_eq (hm : 0 < m) (hn : 0 < n)
    (M : Matrix (Fin m) (Fin n) F) (v v_oracle : Fin n → F) (z : Fin m → F)
    (heq : M *ᵥ v = z) :
    (mvpvStageCircuit hm hn v z).outputProb M v_oracle true = 1 := by
  have h := (compilePhaseQueryAlg_outputProb hm hn v z (orRange m + orRange m)
    (orSearch m) (orSearchInit m) (norm_orSearchInit hm) (orAccept m) M v_oracle).2
  change (mvpvStageCircuit hm hn v z).outputProb M v_oracle true = _ at h
  rw [h, measureProb_run_orSearch hm]
  have hwt : Cslib.BitString.weight (fun i : Fin m => decide ((M *ᵥ v) i ≠ z i)) = 0 := by
    have hfun : (fun i : Fin m => decide ((M *ᵥ v) i ≠ z i)) = fun _ => false := by
      funext i; simp [heq]
    rw [hfun]
    simp [Cslib.BitString.weight]
  rw [hwt, searchAngle_zero]
  simp

/-- One-sided soundness: if `M *ᵥ v ≠ z`, `mvpvStageCircuit` falsely accepts with probability
at most `1 / 3`. -/
public theorem mvpvStageCircuit_true_of_ne (hm : 0 < m) (hn : 0 < n)
    (M : Matrix (Fin m) (Fin n) F) (v v_oracle : Fin n → F) (z : Fin m → F)
    (hne : M *ᵥ v ≠ z) :
    (mvpvStageCircuit hm hn v z).outputProb M v_oracle true ≤ 1 / 3 := by
  have h := (compilePhaseQueryAlg_outputProb hm hn v z (orRange m + orRange m)
    (orSearch m) (orSearchInit m) (norm_orSearchInit hm) (orAccept m) M v_oracle).2
  change (mvpvStageCircuit hm hn v z).outputProb M v_oracle true = _ at h
  rw [h]
  set x : Fin m → Bool := fun i => decide ((M *ᵥ v) i ≠ z i)
  have hex : ∃ i : Fin m, x i = true := by
    by_contra hno
    push Not at hno
    apply hne
    funext i
    by_contra hne_i
    exact hno i (by simp [x, hne_i])
  have hthr : Cslib.threshold m 1 x = true := by
    rw [Cslib.threshold_one_right]; simp [hex]
  have habs := (orSearch_spec hm).2.2 x
  rw [hthr, bitVal_true, abs_le] at habs
  linarith

private theorem orRange_pos (m : ℕ) : 0 < orRange m :=
  Nat.mul_pos (by decide) (Nat.succ_pos _)

/-- Operation list for `mvpvStageFromOracle`: read the vector `v` (`n` vector queries, `0` matrix
queries), then run `mvpvStageCircuit` (`8 * n * orRange m` matrix queries, `0` vector queries). -/
public abbrev mvpvStageOracleOps (m n : ℕ) : List MvMOracleOp :=
  List.replicate n MvMOracleOp.vecFwd ++ mvpvOps n (orRange m + orRange m)

public theorem mvpvStageOracleOps_matrixQueries (m n : ℕ) :
    (mvpvStageOracleOps m n).countP MvMOracleOp.isMatrix =
      4 * n * (orRange m + orRange m) := by
  simp [mvpvStageOracleOps, List.countP_append, mvpvOps_countP_isMatrix]

/-- Single-stage controlled quantum verifier for `M *ᵥ v = z` when BOTH `M` and `v` are given via
oracles: first reads `v` with `readVectorCircuit` (`0` matrix queries), then runs
`mvpvStageCircuit`. -/
public noncomputable def mvpvStageFromOracle (hm : 0 < m) (hn : 0 < n) (z : Fin m → F) :
    CtrlCircuit m n F Bool
      (SeqWork m n F (Fin n → F) Unit (Bool × MvpvSearchWork m × F))
      (mvpvStageOracleOps m n) :=
  let b₂₀ : CtrlBasis m n F Bool (Bool × MvpvSearchWork m × F) :=
    ⟨⟨false, ⟨⟨0, hm⟩, ⟨0, hn⟩⟩, 0⟩, ⟨false, ⟨0, hn⟩, 0⟩, false,
      ⟨false, ⟨⟨(), ⟨0, orRange_pos m⟩⟩,
        ⟨⟨0, hm⟩, false, ⟨(), ⟨0, orRange_pos m⟩⟩⟩⟩, 0⟩⟩
  CtrlCircuit.seq b₂₀ (readVectorCircuit hm hn) (fun v => mvpvStageCircuit hm hn v z)

public theorem mvpvStageFromOracle_outputProb (hm : 0 < m) (hn : 0 < n)
    (z : Fin m → F) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (b : Bool) :
    (mvpvStageFromOracle hm hn z).outputProb M v b =
      (mvpvStageCircuit hm hn v z).outputProb M v b := by
  unfold mvpvStageFromOracle
  rw [CtrlCircuit.seq_outputProb]
  simp_rw [readVectorCircuit_outputProb]
  simp

public theorem mvpvStageFromOracle_true_of_eq (hm : 0 < m) (hn : 0 < n)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (z : Fin m → F) (heq : M *ᵥ v = z) :
    (mvpvStageFromOracle hm hn z).outputProb M v true = 1 := by
  rw [mvpvStageFromOracle_outputProb]
  exact mvpvStageCircuit_true_of_eq hm hn M v v z heq

public theorem mvpvStageFromOracle_true_of_ne (hm : 0 < m) (hn : 0 < n)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (z : Fin m → F) (hne : M *ᵥ v ≠ z) :
    (mvpvStageFromOracle hm hn z).outputProb M v true ≤ 1 / 3 := by
  rw [mvpvStageFromOracle_outputProb]
  exact mvpvStageCircuit_true_of_ne hm hn M v v z hne

/-- Default basis state for `mvpvStageFromOracle`'s workspace. -/
private def mvpvStageBaseBasis (hm : 0 < m) (hn : 0 < n) :
    CtrlBasis m n F Bool (SeqWork m n F (Fin n → F) Unit (Bool × MvpvSearchWork m × F)) :=
  ⟨⟨false, ⟨⟨0, hm⟩, ⟨0, hn⟩⟩, 0⟩, ⟨false, ⟨0, hn⟩, 0⟩, false,
    ⟨⟨⟨false, ⟨⟨0, hm⟩, ⟨0, hn⟩⟩, 0⟩, ⟨false, ⟨0, hn⟩, 0⟩, fun _ => 0, ()⟩,
      ⟨false, ⟨⟨(), ⟨0, orRange_pos m⟩⟩,
        ⟨⟨0, hm⟩, false, ⟨(), ⟨0, orRange_pos m⟩⟩⟩⟩, 0⟩⟩⟩

/-- Operation list for `L` independent repetitions of `mvpvStageFromOracle`. -/
@[expose] public def mvpvRepeatOps (m n : ℕ) : ℕ → List MvMOracleOp
  | 0 => []
  | L + 1 => mvpvRepeatOps m n L ++ mvpvStageOracleOps m n

public theorem mvpvRepeatOps_matrixQueries (m n L : ℕ) :
    (mvpvRepeatOps m n L).countP MvMOracleOp.isMatrix =
      L * (4 * n * (orRange m + orRange m)) := by
  induction L with
  | zero => simp [mvpvRepeatOps]
  | succ L ih =>
    rw [mvpvRepeatOps, List.countP_append, ih, mvpvStageOracleOps_matrixQueries]
    ring

/-- Workspace type for `L` repetitions of `mvpvStageFromOracle`. -/
@[expose] public def MvpvRepeatWork (m n : ℕ) (F : Type) : ℕ → Type
  | 0 => Unit
  | L + 1 =>
    SeqWork m n F Bool (MvpvRepeatWork m n F L)
      (Bool × SeqWork m n F (Fin n → F) Unit (Bool × MvpvSearchWork m × F))

public instance instFintypeMvpvRepeatWork :
    ∀ L : ℕ, Fintype (MvpvRepeatWork m n F L)
  | 0 => inferInstanceAs (Fintype Unit)
  | L + 1 =>
    let _ := instFintypeMvpvRepeatWork L
    inferInstanceAs (Fintype (SeqWork m n F Bool (MvpvRepeatWork m n F L)
      (Bool × SeqWork m n F (Fin n → F) Unit (Bool × MvpvSearchWork m × F))))

private def mvpvRepeatBaseWork (hm : 0 < m) (hn : 0 < n) :
    (L : ℕ) → MvpvRepeatWork m n F L
  | 0 => ()
  | L + 1 =>
    ⟨⟨⟨false, ⟨⟨0, hm⟩, ⟨0, hn⟩⟩, 0⟩, ⟨false, ⟨0, hn⟩, 0⟩, false,
      mvpvRepeatBaseWork hm hn L⟩,
      ⟨false,
        ⟨⟨⟨false, ⟨⟨0, hm⟩, ⟨0, hn⟩⟩, 0⟩, ⟨false, ⟨0, hn⟩, 0⟩, fun _ => 0, ()⟩,
          ⟨false, ⟨⟨(), ⟨0, orRange_pos m⟩⟩,
            ⟨⟨0, hm⟩, false, ⟨(), ⟨0, orRange_pos m⟩⟩⟩⟩, 0⟩⟩⟩⟩

/-- `L`-round repeated quantum verifier for `M *ᵥ v = z`: outputs `true` iff all `L` independent
calls to `mvpvStageFromOracle` accept. -/
public noncomputable def mvpvRepeatCircuit (hm : 0 < m) (hn : 0 < n) (z : Fin m → F) :
    (L : ℕ) → CtrlCircuit m n F Bool (MvpvRepeatWork m n F L) (mvpvRepeatOps m n L)
  | 0 => CtrlCircuit.nop hm hn [] true
  | L + 1 =>
    let _ : DecidableEq (Bool × SeqWork m n F (Fin n → F) Unit (Bool × MvpvSearchWork m × F)) :=
      Classical.decEq _
    let b₂₀ : CtrlBasis m n F Bool
        (Bool × SeqWork m n F (Fin n → F) Unit (Bool × MvpvSearchWork m × F)) :=
      ⟨⟨false, ⟨⟨0, hm⟩, ⟨0, hn⟩⟩, 0⟩, ⟨false, ⟨0, hn⟩, 0⟩, false,
        ⟨false, (mvpvStageBaseBasis (F := F) hm hn).2.2.2⟩⟩
    CtrlCircuit.seq b₂₀
      (mvpvRepeatCircuit hm hn z L)
      (fun ok => (mvpvStageFromOracle hm hn z).mapOut false (fun b => ok && b))

public theorem mvpvRepeatCircuit_outputProb_true (hm : 0 < m) (hn : 0 < n)
    (z : Fin m → F) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (L : ℕ) :
    (mvpvRepeatCircuit hm hn z L).outputProb M v true =
      ((mvpvStageFromOracle hm hn z).outputProb M v true) ^ L := by
  induction L with
  | zero =>
    change (CtrlCircuit.nop (F := F) hm hn [] true).outputProb M v true = _
    rw [CtrlCircuit.nop_outputProb]
    simp
  | succ L ih =>
    let _ : DecidableEq (Bool × SeqWork m n F (Fin n → F) Unit (Bool × MvpvSearchWork m × F)) :=
      Classical.decEq _
    let b₂₀ : CtrlBasis m n F Bool
        (Bool × SeqWork m n F (Fin n → F) Unit (Bool × MvpvSearchWork m × F)) :=
      ⟨⟨false, ⟨⟨0, hm⟩, ⟨0, hn⟩⟩, 0⟩, ⟨false, ⟨0, hn⟩, 0⟩, false,
        ⟨false, (mvpvStageBaseBasis (F := F) hm hn).2.2.2⟩⟩
    change (CtrlCircuit.seq b₂₀ (mvpvRepeatCircuit hm hn z L)
      (fun ok => (mvpvStageFromOracle hm hn z).mapOut false (fun b => ok && b))).outputProb
        M v true = _
    rw [CtrlCircuit.seq_outputProb]
    simp only [Fintype.sum_bool, CtrlCircuit.mapOut_outputProb, Bool.true_and, Bool.false_and]
    simp [ih, pow_succ]

public theorem mvpvRepeatCircuit_true_of_eq (hm : 0 < m) (hn : 0 < n)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (z : Fin m → F) (L : ℕ)
    (heq : M *ᵥ v = z) :
    (mvpvRepeatCircuit hm hn z L).outputProb M v true = 1 := by
  rw [mvpvRepeatCircuit_outputProb_true, mvpvStageFromOracle_true_of_eq hm hn M v z heq, one_pow]

public theorem mvpvRepeatCircuit_true_of_ne (hm : 0 < m) (hn : 0 < n)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (z : Fin m → F) (L : ℕ)
    (hne : M *ᵥ v ≠ z) :
    (mvpvRepeatCircuit hm hn z L).outputProb M v true ≤ (1 / 3 : ℝ) ^ L := by
  rw [mvpvRepeatCircuit_outputProb_true]
  exact pow_le_pow_left₀ (CtrlCircuit.outputProb_nonneg _ M v true)
    (mvpvStageFromOracle_true_of_ne hm hn M v z hne) L

/-- Helper: `(1 / 3 : ℝ) ^ L ≤ ε` whenever `0 < ε` and `L = ⌈log (1 / ε) / log 3⌉ + 1`. -/
public theorem one_third_pow_le_of_ceil_log {ε : ℝ} (hε : 0 < ε) :
    (1 / 3 : ℝ) ^ (Nat.ceil (Real.log (1 / ε) / Real.log 3) + 1) ≤ ε := by
  set L := Nat.ceil (Real.log (1 / ε) / Real.log 3) + 1
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hL : Real.log (1 / ε) / Real.log 3 ≤ (L : ℝ) := by
    have h1 : Real.log (1 / ε) / Real.log 3 ≤ (Nat.ceil (Real.log (1 / ε) / Real.log 3) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil (Real.log (1 / ε) / Real.log 3) : ℝ) ≤ (L : ℝ) := by
      simp [L]
    linarith
  have hmul : Real.log (1 / ε) ≤ (L : ℝ) * Real.log 3 := (div_le_iff₀ hlog3).mp hL
  have hexp : 1 / ε ≤ (3 : ℝ) ^ L := by
    have h1 : Real.exp (Real.log (1 / ε)) ≤ Real.exp ((L : ℝ) * Real.log 3) :=
      Real.exp_le_exp.mpr hmul
    rw [Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log (by norm_num)] at h1
    exact h1
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ L := by positivity
  rw [one_div, inv_pow, inv_le_comm₀ h3pos hε]
  simpa [one_div] using hexp

end MvPVStages

/-! ### Lemma 3.7: Quantum Verification of Noisy Matrix-Vector Product Oracles -/

section Lemma37

variable {n : ℕ} {F : Type} [CommRing F] [Fintype F] [DecidableEq F]

/-- **Lemma 3.7 (Quantum MvPV for a noisy quantum algorithm `A`)**:
Given any quantum algorithm `A : QuantumMvMAlg n n F` and target error `ε ∈ (0, 1]`, there exists
a quantum query algorithm `V` outputting `(z, ok) ∈ F^n × Bool` such that:
1. `V` makes at most `2 * A.matrixQueries + 64 * n * (√n + 1) * (⌈log(1/ε) / log 3⌉ + 1)` matrix
   queries (i.e., `O(A.matrixQueries + n^{3/2} log(1/ε))`);
2. On every `(M, v)`, `V` outputs `(M *ᵥ v, true)` with probability `successProb A M v` and never
   falsely rejects `M *ᵥ v` (`outputProb M v (M *ᵥ v, false) = 0`);
3. The total probability of outputting a wrong product `z ≠ M *ᵥ v` marked as valid (`ok = true`)
   is at most `ε * (1 - successProb A M v)`, and the probability of flagging an error (`ok = false`)
   is at least `(1 - ε) * (1 - successProb A M v)`. -/
public theorem noisy_quantum_mvpv (hn : 0 < n) (A : QuantumMvMAlg n n F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : QuantumQueryAlg n n F ((Fin n → F) × Bool)),
      let L : ℕ := Nat.ceil (Real.log (1 / ε) / Real.log 3) + 1
      (V.matrixQueries : ℝ) ≤
        2 * (A.matrixQueries : ℝ) + 64 * (n : ℝ) * (Real.sqrt n + 1) * (L : ℝ) ∧
      ∀ (M : Matrix (Fin n) (Fin n) F) (v : Fin n → F),
        V.outputProb M v (M *ᵥ v, true) = successProb A M v ∧
        V.outputProb M v (M *ᵥ v, false) = 0 ∧
        (∑ z ∈ univ.filter (fun z => z ≠ M *ᵥ v), V.outputProb M v (z, true)) ≤
          ε * (1 - successProb A M v) ∧
        (1 - ε) * (1 - successProb A M v) ≤
          ∑ z ∈ univ.filter (fun z => z ≠ M *ᵥ v), V.outputProb M v (z, false) := by
  let L : ℕ := Nat.ceil (Real.log (1 / ε) / Real.log 3) + 1
  let _ : DecidableEq (Bool × MvpvRepeatWork n n F L) := Classical.decEq _
  let _ : DecidableEq (SeqWork n n F (Fin n → F) A.W (Bool × MvpvRepeatWork n n F L)) :=
    Classical.decEq _
  let b₂₀ : CtrlBasis n n F ((Fin n → F) × Bool) (Bool × MvpvRepeatWork n n F L) :=
    ⟨⟨false, ⟨⟨0, hn⟩, ⟨0, hn⟩⟩, 0⟩, ⟨false, ⟨0, hn⟩, 0⟩, (fun _ => 0, false),
      (false, mvpvRepeatBaseWork hn hn L)⟩
  let C := CtrlCircuit.seq b₂₀ (CtrlCircuit.ofRaw A)
    (fun z => (mvpvRepeatCircuit hn hn z L).mapOut (fun _ => 0, false) (fun ok => (z, ok)))
  refine ⟨C.toRaw, ?_, ?_⟩
  · -- Matrix query bound.
    have hmq : C.toRaw.matrixQueries =
        2 * (A.ops.countP MvMOracleOp.isMatrix +
          L * (4 * n * (orRange n + orRange n))) := by
      rw [CtrlCircuit.toRaw_matrixQueries]
      simp [List.countP_append, mvpvRepeatOps_matrixQueries]
    rw [hmq, ← A.matrixQueries_eq]
    have hstage := mvpvStageCircuit_matrixQueries_le hn n
    rw [mvpvOps_countP_isMatrix] at hstage
    have hcast : ((2 * (A.matrixQueries + L * (4 * n * (orRange n + orRange n))) : ℕ) : ℝ) =
        2 * (A.matrixQueries : ℝ) +
          2 * (L : ℝ) * ((4 * n * (orRange n + orRange n) : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcast]
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  · intro M v
    have hout : ∀ (z : Fin n → F) (ok : Bool),
        C.toRaw.outputProb M v (z, ok) =
          A.outputProb M v z * (mvpvRepeatCircuit hn hn z L).outputProb M v ok := by
      intro z ok
      rw [CtrlCircuit.toRaw_outputProb]
      simp only [C]
      rw [CtrlCircuit.seq_outputProb]
      have hterm : ∀ z' : Fin n → F,
          (CtrlCircuit.ofRaw A).outputProb M v z' *
            ((mvpvRepeatCircuit hn hn z' L).mapOut (fun _ => 0, false)
              (fun b => (z', b))).outputProb M v (z, ok) =
          if z' = z then
            A.outputProb M v z * (mvpvRepeatCircuit hn hn z L).outputProb M v ok
          else 0 := by
        intro z'
        rw [CtrlCircuit.ofRaw_outputProb, CtrlCircuit.mapOut_outputProb]
        by_cases hz : z' = z
        · subst hz
          simp only [↓reduceIte, Prod.mk.injEq, true_and, Fintype.sum_bool]
          cases ok <;> simp
        · simp only [hz, ↓reduceIte, Prod.mk.injEq, false_and, Finset.sum_const_zero, mul_zero]
      simp_rw [hterm]
      simp
    have htrue_eq : (mvpvRepeatCircuit hn hn (M *ᵥ v) L).outputProb M v true = 1 :=
      mvpvRepeatCircuit_true_of_eq hn hn M v (M *ᵥ v) L rfl
    have hfalse_eq : (mvpvRepeatCircuit hn hn (M *ᵥ v) L).outputProb M v false = 0 := by
      have hsum := (mvpvRepeatCircuit hn hn (M *ᵥ v) L).sum_outputProb M v
      rw [Fintype.sum_bool, htrue_eq] at hsum
      linarith
    have hpow : (1 / 3 : ℝ) ^ L ≤ ε := one_third_pow_le_of_ceil_log hε
    have hsum_ne : ∑ z ∈ univ.filter (fun z => z ≠ M *ᵥ v), A.outputProb M v z =
        1 - successProb A M v := by
      have htot := A.sum_outputProb M v
      rw [← Finset.add_sum_erase _ _ (mem_univ (M *ᵥ v))] at htot
      have hfil : univ.filter (fun z : Fin n → F => z ≠ M *ᵥ v) = univ.erase (M *ᵥ v) := by
        ext z; simp
      rw [hfil, successProb_eq]
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hout, htrue_eq, mul_one, successProb_eq]
    · rw [hout, hfalse_eq, mul_zero]
    · calc ∑ z ∈ univ.filter (fun z => z ≠ M *ᵥ v), C.toRaw.outputProb M v (z, true)
          = ∑ z ∈ univ.filter (fun z => z ≠ M *ᵥ v),
              A.outputProb M v z * (mvpvRepeatCircuit hn hn z L).outputProb M v true := by
            refine Finset.sum_congr rfl fun z _ => hout z true
        _ ≤ ∑ z ∈ univ.filter (fun z => z ≠ M *ᵥ v), A.outputProb M v z * ε := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hne : M *ᵥ v ≠ z := (mem_filter.mp hz).2.symm
            exact mul_le_mul_of_nonneg_left
              ((mvpvRepeatCircuit_true_of_ne hn hn M v z L hne).trans hpow)
              (A.outputProb_nonneg M v z)
        _ = ε * ∑ z ∈ univ.filter (fun z => z ≠ M *ᵥ v), A.outputProb M v z := by
            rw [← Finset.sum_mul, mul_comm]
        _ = ε * (1 - successProb A M v) := by rw [hsum_ne]
    · calc (1 - ε) * (1 - successProb A M v)
          = ∑ z ∈ univ.filter (fun z => z ≠ M *ᵥ v), A.outputProb M v z * (1 - ε) := by
            rw [← hsum_ne, ← Finset.sum_mul, mul_comm]
        _ ≤ ∑ z ∈ univ.filter (fun z => z ≠ M *ᵥ v),
              A.outputProb M v z * (mvpvRepeatCircuit hn hn z L).outputProb M v false := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hne : M *ᵥ v ≠ z := (mem_filter.mp hz).2.symm
            have hsum := (mvpvRepeatCircuit hn hn z L).sum_outputProb M v
            rw [Fintype.sum_bool] at hsum
            have htrue_le : (mvpvRepeatCircuit hn hn z L).outputProb M v true ≤ ε :=
              (mvpvRepeatCircuit_true_of_ne hn hn M v z L hne).trans hpow
            have hfalse_ge : 1 - ε ≤ (mvpvRepeatCircuit hn hn z L).outputProb M v false := by
              linarith
            exact mul_le_mul_of_nonneg_left hfalse_ge (A.outputProb_nonneg M v z)
        _ = ∑ z ∈ univ.filter (fun z => z ≠ M *ᵥ v), C.toRaw.outputProb M v (z, false) := by
            refine Finset.sum_congr rfl fun z _ => (hout z false).symm

/-- **Lemma 3.7 (Noisy-oracle formulation)**:
Given a `NoisyQuantumOracle` `U` for `v ↦ M *ᵥ v` (with success amplitude `βSucc v` and failure
amplitude `βFail v`), combining one measurement of `U.unitary |v, 0⟩` with `mvpvRepeatCircuit`
for `L = ⌈log(1 / ε) / log 3⌉ + 1` rounds yields an `O(n^{3/2} log(1 / ε))`-query verifier that
returns `(M *ᵥ v, true)` with exact probability `‖U.βSucc v‖²`, and flags `(z ≠ M *ᵥ v, false)`
with probability at least `(1 - ε) * ‖U.βFail v‖²`. -/
public theorem noisy_quantum_mvpv_oracle (hn : 0 < n) (M : Matrix (Fin n) (Fin n) F)
    (U : NoisyQuantumOracle n n F (fun v => M *ᵥ v)) {ε : ℝ} (hε : 0 < ε) :
    let L : ℕ := Nat.ceil (Real.log (1 / ε) / Real.log 3) + 1
    let prob (v z : Fin n → F) (ok : Bool) : ℝ :=
      ‖(U.unitary (ket (v, (0 : Fin n → F)))).ofLp (v, z)‖ ^ 2 *
        (mvpvRepeatCircuit hn hn z L).outputProb M v ok
    (((mvpvRepeatOps n n L).countP MvMOracleOp.isMatrix : ℕ) : ℝ) ≤
        32 * (n : ℝ) * (Real.sqrt n + 1) * (L : ℝ) ∧
    ∀ v : Fin n → F,
      prob v (M *ᵥ v) true = ‖U.βSucc v‖ ^ 2 ∧
      prob v (M *ᵥ v) false = 0 ∧
      (∑ z ∈ univ.filter (fun z => z ≠ M *ᵥ v), prob v z true) ≤ ε * ‖U.βFail v‖ ^ 2 ∧
      (1 - ε) * ‖U.βFail v‖ ^ 2 ≤ ∑ z ∈ univ.filter (fun z => z ≠ M *ᵥ v), prob v z false := by
  intro L prob
  constructor
  · rw [mvpvRepeatOps_matrixQueries]
    have hstage := mvpvStageCircuit_matrixQueries_le hn n
    rw [mvpvOps_countP_isMatrix] at hstage
    have hcast : ((L * (4 * n * (orRange n + orRange n)) : ℕ) : ℝ) =
        (L : ℝ) * ((4 * n * (orRange n + orRange n) : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  · intro v
    have htrue_eq : (mvpvRepeatCircuit hn hn (M *ᵥ v) L).outputProb M v true = 1 :=
      mvpvRepeatCircuit_true_of_eq hn hn M v (M *ᵥ v) L rfl
    have hfalse_eq : (mvpvRepeatCircuit hn hn (M *ᵥ v) L).outputProb M v false = 0 := by
      have hsum := (mvpvRepeatCircuit hn hn (M *ᵥ v) L).sum_outputProb M v
      rw [Fintype.sum_bool, htrue_eq] at hsum
      linarith
    have hpow : (1 / 3 : ℝ) ^ L ≤ ε := one_third_pow_le_of_ceil_log hε
    have hsum_err :
        ∑ z ∈ univ.filter (fun z => z ≠ M *ᵥ v),
          ‖(U.unitary (ket (v, (0 : Fin n → F)))).ofLp (v, z)‖ ^ 2 = ‖U.βFail v‖ ^ 2 := by
      have hnorm_err : ∑ z : Fin n → F, ‖(U.errState v 0).ofLp z‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, U.norm_err, one_pow]
      have hzero : ‖(U.errState v 0).ofLp (M *ᵥ v)‖ ^ 2 = 0 := by
        have := U.err_ortho v 0
        rw [zero_add] at this
        simp [this]
      calc ∑ z ∈ univ.filter (fun z => z ≠ M *ᵥ v),
            ‖(U.unitary (ket (v, (0 : Fin n → F)))).ofLp (v, z)‖ ^ 2
          = ∑ z ∈ univ.filter (fun z => z ≠ M *ᵥ v),
              ‖U.βFail v‖ ^ 2 * ‖(U.errState v 0).ofLp z‖ ^ 2 := by
            refine Finset.sum_congr rfl fun z hz => ?_
            have hne : z ≠ M *ᵥ v := (mem_filter.mp hz).2
            rw [U.apply_ket, zero_add]
            simp [hne, mul_pow]
        _ = ‖U.βFail v‖ ^ 2 *
              ∑ z ∈ univ.filter (fun z => z ≠ M *ᵥ v), ‖(U.errState v 0).ofLp z‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ = ‖U.βFail v‖ ^ 2 * ∑ z : Fin n → F, ‖(U.errState v 0).ofLp z‖ ^ 2 := by
            congr 1
            rw [← Finset.add_sum_erase _ _ (mem_univ (M *ᵥ v)), hzero, zero_add]
            congr 1; ext z; simp
        _ = ‖U.βFail v‖ ^ 2 := by rw [hnorm_err, mul_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [prob, htrue_eq, mul_one]
      have := U.prob_correct v 0
      simpa [zero_add] using this
    · simp only [prob, hfalse_eq, mul_zero]
    · calc ∑ z ∈ univ.filter (fun z => z ≠ M *ᵥ v), prob v z true
          ≤ ∑ z ∈ univ.filter (fun z => z ≠ M *ᵥ v),
              ‖(U.unitary (ket (v, (0 : Fin n → F)))).ofLp (v, z)‖ ^ 2 * ε := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hne : M *ᵥ v ≠ z := (mem_filter.mp hz).2.symm
            exact mul_le_mul_of_nonneg_left
              ((mvpvRepeatCircuit_true_of_ne hn hn M v z L hne).trans hpow) (sq_nonneg _)
        _ = ε * ∑ z ∈ univ.filter (fun z => z ≠ M *ᵥ v),
              ‖(U.unitary (ket (v, (0 : Fin n → F)))).ofLp (v, z)‖ ^ 2 := by
            rw [← Finset.sum_mul, mul_comm]
        _ = ε * ‖U.βFail v‖ ^ 2 := by rw [hsum_err]
    · calc (1 - ε) * ‖U.βFail v‖ ^ 2
          = ∑ z ∈ univ.filter (fun z => z ≠ M *ᵥ v),
              ‖(U.unitary (ket (v, (0 : Fin n → F)))).ofLp (v, z)‖ ^ 2 * (1 - ε) := by
            rw [← hsum_err, ← Finset.sum_mul, mul_comm]
        _ ≤ ∑ z ∈ univ.filter (fun z => z ≠ M *ᵥ v), prob v z false := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hne : M *ᵥ v ≠ z := (mem_filter.mp hz).2.symm
            have hsum := (mvpvRepeatCircuit hn hn z L).sum_outputProb M v
            rw [Fintype.sum_bool] at hsum
            have htrue_le : (mvpvRepeatCircuit hn hn z L).outputProb M v true ≤ ε :=
              (mvpvRepeatCircuit_true_of_ne hn hn M v z L hne).trans hpow
            exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

end Lemma37

end Papers.arxiv_2510_15721
