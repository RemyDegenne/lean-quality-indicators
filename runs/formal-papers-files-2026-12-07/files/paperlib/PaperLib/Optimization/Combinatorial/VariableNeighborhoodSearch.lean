/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.Extr

/-!
# Variable Neighborhood Descent, General Variable Neighborhood Search, and Dual-Bound Gaps

Domain-agnostic mathematical infrastructure for Variable Neighborhood Descent (VND), General
Variable Neighborhood Search (GVNS), and dual-bound optimality-gap / objective-ratio calculus on an
arbitrary solution space `X : Type*` and an ordered objective codomain `α : Type*`, proved
unconditionally under standard Lean axioms:

1. **Monotone improvement acceptance (`PaperLib.Optimization.acceptIfBetter`)**: strict-improvement
   acceptance step on `[LT α]` with component characterizations, objective descent (`[Preorder α]`),
   and invariant preservation.
2. **Local optimality and ordered VND (`PaperLib.Optimization.IsLocalMinimum`,
   `PaperLib.Optimization.vndSweepFrom`, `PaperLib.Optimization.vndSweep`,
   `PaperLib.Optimization.vndLoop`)**: neighborhood local optimality, `IsMinOn` bridge, ordered
   sweep characterizations, fuel-bounded VND loop, fuel stability, and finite-image convergence
   (`PaperLib.Optimization.exists_vndLoop_converged_of_finite`) in at most
   `(f '' {y | Feas y}).ncard` iterations.
3. **General Variable Neighborhood Search (`PaperLib.Optimization.gvnsRound`,
   `PaperLib.Optimization.gvnsLoop`, `PaperLib.Optimization.gvnsRun`)**: canonical shake-and-VND
   rounds allowing uphill shaking followed by incumbent-compared VND intensification, initial VND
   intensification in `gvnsRun`, feasibility preservation, monotone descent, VND-local optimality of
   converged runs, and dual-bound sandwich inequalities (`PaperLib.Optimization.gvnsRun_sandwich`).
4. **Dual-bound optimality gap and reference objective ratio (`PaperLib.Optimization.optimalityGap`,
   `PaperLib.Optimization.objectiveRatio`)**: explicitly guarded calculus over `ℝ`, including
   tightness monotonicity, ratio comparisons, and the reciprocal identity
   `PaperLib.Optimization.optimalityGap_eq_inv_objectiveRatio_sub_one`.

## Main declarations

- `PaperLib.Optimization.acceptIfBetter`, `PaperLib.Optimization.acceptIfBetter_fst_eq_true_iff`,
  `PaperLib.Optimization.acceptIfBetter_fst_eq_false_iff`,
  `PaperLib.Optimization.acceptIfBetter_snd_le`,
  `PaperLib.Optimization.acceptIfBetter_snd_lt_of_fst`,
  `PaperLib.Optimization.acceptIfBetter_preserves`.
- `PaperLib.Optimization.IsLocalMinimum`, `PaperLib.Optimization.isLocalMinimum_of_isMinOn`,
  `PaperLib.Optimization.vndSweepFrom`, `PaperLib.Optimization.vndSweep`,
  `PaperLib.Optimization.vndSweep_snd_le`,
  `PaperLib.Optimization.vndSweep_fst_eq_true_iff_exists_lt`,
  `PaperLib.Optimization.vndSweep_fst_eq_false_iff_isLocalMinimum`,
  `PaperLib.Optimization.vndLoop`, `PaperLib.Optimization.vndLoop_isLocalMinimum_of_fst`,
  `PaperLib.Optimization.vndLoop_converges_of_ncard_le`,
  `PaperLib.Optimization.exists_vndLoop_converged_of_finite`.
- `PaperLib.Optimization.gvnsRound`, `PaperLib.Optimization.gvnsRound_of_lt`,
  `PaperLib.Optimization.gvnsRound_of_not_lt`, `PaperLib.Optimization.gvnsRound_fst_eq_zero_iff`,
  `PaperLib.Optimization.gvnsRound_snd_lt_of_fst_eq_zero`,
  `PaperLib.Optimization.gvnsRound_snd_eq_of_fst_ne_zero`, `PaperLib.Optimization.gvnsLoop`,
  `PaperLib.Optimization.gvnsRun`, `PaperLib.Optimization.gvnsRun_preserves`,
  `PaperLib.Optimization.gvnsRun_obj_le`, `PaperLib.Optimization.gvnsRound_snd_le_shake`,
  `PaperLib.Optimization.gvnsRun_isLocalMinimum_of_converged`,
  `PaperLib.Optimization.gvnsRun_isLocalMinimum_of_finite`,
  `PaperLib.Optimization.gvnsRun_sandwich`.
- `PaperLib.Optimization.optimalityGap`, `PaperLib.Optimization.optimalityGap_nonneg`,
  `PaperLib.Optimization.optimalityGap_le_of_le`, `PaperLib.Optimization.optimalityGap_mono_left`,
  `PaperLib.Optimization.objectiveRatio`, `PaperLib.Optimization.objectiveRatio_lt_one_iff`,
  `PaperLib.Optimization.one_lt_objectiveRatio_iff`,
  `PaperLib.Optimization.objectiveRatio_le_one_iff`,
  `PaperLib.Optimization.one_le_objectiveRatio_iff`,
  `PaperLib.Optimization.optimalityGap_eq_inv_objectiveRatio_sub_one`.

## References

- N. Mladenović and P. Hansen, *Variable neighborhood search*, Computers & Operations Research
  **24** (1997), no. 11, 1097–1100, `doi:10.1016/s0305-0548(97)00031-2`, `Zbl 0889.90119`.
- P. Hansen and N. Mladenović, *Variable neighborhood search: Principles and applications*,
  European Journal of Operational Research **130** (2001), no. 3, 449–467,
  `doi:10.1016/s0377-2217(00)00100-4`, `Zbl 0981.90063`.
- P. Siarry and Z. Michalewicz (eds.), *Advances in Metaheuristics for Hard Optimization*,
  Springer, Berlin, 2007, `doi:10.1007/978-3-540-72960-0`.
- B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, Algorithms and
  Combinatorics, vol. 21, Springer, Berlin, 2012, `doi:10.1007/3-540-29297-7`.
-/

public section

namespace PaperLib.Optimization

/-! ### Monotone improvement acceptance -/

section AcceptIfBetter

variable {X α : Type*}

/-- Accept `step x` if it strictly improves `f` (`f (step x) < f x`), returning `(true, step x)`
on strict improvement and `(false, x)` otherwise. -/
noncomputable def acceptIfBetter [LT α] (f : X → α) (step : X → X) (x : X) : Bool × X := by
  classical exact if f (step x) < f x then (true, step x) else (false, x)

/-- Definitional formula for `acceptIfBetter`. -/
theorem acceptIfBetter_def [LT α] (f : X → α) (step : X → X) (x : X) :
    acceptIfBetter f step x =
      (by classical exact if f (step x) < f x then (true, step x) else (false, x)) := by
  rw [acceptIfBetter]

@[simp, grind =]
theorem acceptIfBetter_fst_eq_true_iff [LT α] {f : X → α} {step : X → X} {x : X} :
    (acceptIfBetter f step x).1 = true ↔ f (step x) < f x := by
  classical rw [acceptIfBetter_def]; split_ifs with h <;> simp [h]

@[simp, grind =]
theorem acceptIfBetter_fst_eq_false_iff [LT α] {f : X → α} {step : X → X} {x : X} :
    (acceptIfBetter f step x).1 = false ↔ ¬ f (step x) < f x := by
  classical rw [acceptIfBetter_def]; split_ifs with h <;> simp [h]

@[simp, grind =]
theorem acceptIfBetter_snd_of_lt [LT α] {f : X → α} {step : X → X} {x : X}
    (h : f (step x) < f x) : (acceptIfBetter f step x).2 = step x := by
  classical simp [acceptIfBetter_def, h]

@[simp, grind =]
theorem acceptIfBetter_snd_of_le [Preorder α] {f : X → α} {step : X → X} {x : X}
    (h : f x ≤ f (step x)) : (acceptIfBetter f step x).2 = x := by
  classical simp [acceptIfBetter_def, not_lt_of_ge h]

/-- `acceptIfBetter` never worsens the objective value on a preorder. -/
theorem acceptIfBetter_snd_le [Preorder α] (f : X → α) (step : X → X) (x : X) :
    f (acceptIfBetter f step x).2 ≤ f x := by
  classical rw [acceptIfBetter_def]; split_ifs with h; exacts [le_of_lt h, le_rfl]

/-- On a linear order, `acceptIfBetter` returns a state with objective at most `f (step x)`. -/
theorem acceptIfBetter_snd_le_step [LinearOrder α] (f : X → α) (step : X → X) (x : X) :
    f (acceptIfBetter f step x).2 ≤ f (step x) := by
  classical rw [acceptIfBetter_def]; split_ifs with h; exacts [le_rfl, le_of_not_gt h]

/-- When `acceptIfBetter` reports acceptance, the objective strictly decreases. -/
theorem acceptIfBetter_snd_lt_of_fst [LT α] {f : X → α} {step : X → X} {x : X}
    (h : (acceptIfBetter f step x).1 = true) : f (acceptIfBetter f step x).2 < f x := by
  have hlt := acceptIfBetter_fst_eq_true_iff.mp h
  simpa [acceptIfBetter_snd_of_lt hlt] using hlt

/-- When `acceptIfBetter` rejects the step, the state is unchanged. -/
theorem acceptIfBetter_snd_eq_of_fst_eq_false [LT α] {f : X → α} {step : X → X} {x : X}
    (h : (acceptIfBetter f step x).1 = false) : (acceptIfBetter f step x).2 = x := by
  classical simp [acceptIfBetter_def, acceptIfBetter_fst_eq_false_iff.mp h]

/-- `acceptIfBetter` preserves any predicate satisfied by both `x` and `step x`. -/
theorem acceptIfBetter_preserves [LT α] {Feas : X → Prop} {f : X → α} {step : X → X} {x : X}
    (hx : Feas x) (hStep : Feas (step x)) : Feas (acceptIfBetter f step x).2 := by
  classical rw [acceptIfBetter_def]; split_ifs; exacts [hStep, hx]

end AcceptIfBetter

/-! ### Local optimality and ordered Variable Neighborhood Descent -/

section LocalMinimumAndVND

variable {X α : Type*} {m : ℕ}

/-- A point `x : X` is a *local minimum* of `f : X → α` with respect to neighborhood operators
`N : Fin m → X → X` if `f x ≤ f (N k x)` for every `k : Fin m`. -/
@[expose]
def IsLocalMinimum [LE α] (f : X → α) (N : Fin m → X → X) (x : X) : Prop :=
  ∀ k : Fin m, f x ≤ f (N k x)

/-- Definitional formula for `IsLocalMinimum`. -/
theorem isLocalMinimum_def [LE α] (f : X → α) (N : Fin m → X → X) (x : X) :
    IsLocalMinimum f N x = ∀ k : Fin m, f x ≤ f (N k x) := rfl

/-- Universal quantifier characterization of `IsLocalMinimum`. -/
theorem isLocalMinimum_iff [LE α] {f : X → α} {N : Fin m → X → X} {x : X} :
    IsLocalMinimum f N x ↔ ∀ k : Fin m, f x ≤ f (N k x) := Iff.rfl

/-- Any global minimizer of `f` on `s` is a local minimum for neighborhood operators into `s`. -/
theorem isLocalMinimum_of_isMinOn [Preorder α] {f : X → α} {s : Set X} {N : Fin m → X → X} {x : X}
    (hMin : IsMinOn f s x) (hN : ∀ k : Fin m, N k x ∈ s) : IsLocalMinimum f N x :=
  fun k ↦ hMin (hN k)

/-- Ordered VND neighborhood sweep from index `k`: tries `N k`, returning `(true, N k x)` on
strict improvement and otherwise advancing to `k + 1`, stopping at `m` with `(false, x)`. -/
noncomputable def vndSweepFrom [LT α] (f : X → α) (N : Fin m → X → X) (k : ℕ) (x : X) :
    Bool × X :=
  if hk : k < m then
    let r := acceptIfBetter f (N ⟨k, hk⟩) x
    if r.1 then r else vndSweepFrom f N (k + 1) x
  else
    (false, x)
termination_by m - k

/-- Once the sweep index reaches `m`, `vndSweepFrom` terminates with `(false, x)`. -/
theorem vndSweepFrom_of_ge [LT α] (f : X → α) (N : Fin m → X → X) {k : ℕ} (hk : m ≤ k) (x : X) :
    vndSweepFrom f N k x = (false, x) := by
  rw [vndSweepFrom]; simp [not_lt.mpr hk]

/-- Unfolding equation for `vndSweepFrom` at an active index `k < m`. -/
theorem vndSweepFrom_of_lt [LT α] (f : X → α) (N : Fin m → X → X) {k : ℕ} (hk : k < m) (x : X) :
    vndSweepFrom f N k x =
      let r := acceptIfBetter f (N ⟨k, hk⟩) x
      if r.1 then r else vndSweepFrom f N (k + 1) x := by
  rw [vndSweepFrom]; simp [hk]

/-- Full ordered Variable Neighborhood Descent sweep over `N : Fin m → X → X` from index `0`. -/
noncomputable def vndSweep [LT α] (f : X → α) (N : Fin m → X → X) (x : X) : Bool × X :=
  vndSweepFrom f N 0 x

/-- Definitional formula for `vndSweep`. -/
theorem vndSweep_def [LT α] (f : X → α) (N : Fin m → X → X) (x : X) :
    vndSweep f N x = vndSweepFrom f N 0 x := by rw [vndSweep]

private lemma vndSweepFrom_spec [LT α] (f : X → α) (N : Fin m → X → X) (x : X) (k : ℕ) :
    ((vndSweepFrom f N k x).1 = true ∧
      ∃ i : Fin m, k ≤ i.1 ∧ f (N i x) < f x ∧ (vndSweepFrom f N k x).2 = N i x) ∨
    ((vndSweepFrom f N k x).1 = false ∧ (vndSweepFrom f N k x).2 = x ∧
      ∀ i : Fin m, k ≤ i.1 → ¬ f (N i x) < f x) := by
  induction h : m - k generalizing k with
  | zero =>
    rw [vndSweepFrom_of_ge f N (by omega)]
    exact Or.inr ⟨rfl, rfl, fun i hi ↦ by omega⟩
  | succ d ih =>
    have hk : k < m := by omega
    rw [vndSweepFrom_of_lt f N hk]; dsimp only
    split_ifs with hr
    · have hlt := acceptIfBetter_fst_eq_true_iff.mp hr
      exact Or.inl ⟨hr, ⟨k, hk⟩, le_rfl, hlt, acceptIfBetter_snd_of_lt hlt⟩
    · have hnot : ¬ f (N ⟨k, hk⟩ x) < f x := by simpa [acceptIfBetter_fst_eq_true_iff] using hr
      rcases ih (k + 1) (by omega) with ⟨ht, i, hi, hlt, heq⟩ | ⟨hf, heq, hall⟩
      · exact Or.inl ⟨ht, i, by omega, hlt, heq⟩
      · refine Or.inr ⟨hf, heq, fun i hi ↦ ?_⟩
        by_cases hik : k + 1 ≤ i.1
        · exact hall i hik
        · exact (Fin.ext (show i.1 = k by omega) : i = ⟨k, hk⟩) ▸ hnot

/-- `vndSweep` preserves any feasibility predicate closed under `N` at `x`. -/
theorem vndSweep_preserves [LT α] {Feas : X → Prop} {f : X → α} {N : Fin m → X → X} {x : X}
    (hx : Feas x) (hN : ∀ i : Fin m, Feas (N i x)) : Feas (vndSweep f N x).2 := by
  rcases vndSweepFrom_spec f N x 0 with ⟨_, i, _, _, heq⟩ | ⟨_, heq, _⟩
  · rw [vndSweep_def, heq]; exact hN i
  · rw [vndSweep_def, heq]; exact hx

/-- `vndSweep` never worsens the objective value on a preorder. -/
theorem vndSweep_snd_le [Preorder α] (f : X → α) (N : Fin m → X → X) (x : X) :
    f (vndSweep f N x).2 ≤ f x := by
  rcases vndSweepFrom_spec f N x 0 with ⟨_, i, _, hlt, heq⟩ | ⟨_, heq, _⟩
  · rw [vndSweep_def, heq]; exact le_of_lt hlt
  · rw [vndSweep_def, heq]

/-- When `vndSweep` reports improvement, the objective strictly decreases. -/
theorem vndSweep_snd_lt_of_fst [LT α] {f : X → α} {N : Fin m → X → X} {x : X}
    (h : (vndSweep f N x).1 = true) : f (vndSweep f N x).2 < f x := by
  rcases vndSweepFrom_spec f N x 0 with ⟨_, i, _, hlt, heq⟩ | ⟨hf, _, _⟩
  · rw [vndSweep_def, heq]; exact hlt
  · rw [vndSweep_def, hf] at h; exact absurd h (by decide)

/-- When `vndSweep` reports no improvement, the returned state equals `x`. -/
theorem vndSweep_snd_eq_of_fst_eq_false [LT α] {f : X → α} {N : Fin m → X → X} {x : X}
    (h : (vndSweep f N x).1 = false) : (vndSweep f N x).2 = x := by
  rcases vndSweepFrom_spec f N x 0 with ⟨ht, _⟩ | ⟨_, heq, _⟩
  · rw [vndSweep_def, ht] at h; exact absurd h (by decide)
  · rw [vndSweep_def, heq]

/-- `vndSweep` reports improvement if and only if some neighborhood strictly decreases `f x`. -/
theorem vndSweep_fst_eq_true_iff_exists_lt [LT α] {f : X → α} {N : Fin m → X → X} {x : X} :
    (vndSweep f N x).1 = true ↔ ∃ k : Fin m, f (N k x) < f x := by
  rcases vndSweepFrom_spec f N x 0 with ⟨ht, i, _, hlt, _⟩ | ⟨hf, _, hall⟩
  · exact ⟨fun _ ↦ ⟨i, hlt⟩, fun _ ↦ ht⟩
  · exact ⟨fun h ↦ by rw [vndSweep_def, hf] at h; exact absurd h (by decide),
      fun ⟨i, hlt⟩ ↦ absurd hlt (hall i (Nat.zero_le _))⟩

/-- On a linear order, `vndSweep` reports no improvement iff `x` is a local minimum for `N`. -/
theorem vndSweep_fst_eq_false_iff_isLocalMinimum [LinearOrder α] {f : X → α} {N : Fin m → X → X}
    {x : X} : (vndSweep f N x).1 = false ↔ IsLocalMinimum f N x := by
  rw [Bool.eq_false_iff, ne_eq, vndSweep_fst_eq_true_iff_exists_lt, isLocalMinimum_iff]
  push Not
  rfl

/-- Fuel-bounded Variable Neighborhood Descent loop: repeats `vndSweep` until a sweep finds no
improving neighborhood (returning `(true, x)` to signal convergence) or `fuel` is exhausted
(returning `(false, x)`). -/
noncomputable def vndLoop [LT α] (f : X → α) (N : Fin m → X → X) : ℕ → X → Bool × X
  | 0, x => (false, x)
  | fuel + 1, x =>
    let r := vndSweep f N x
    if r.1 then vndLoop f N fuel r.2 else (true, r.2)

@[simp, grind =]
theorem vndLoop_zero [LT α] (f : X → α) (N : Fin m → X → X) (x : X) :
    vndLoop f N 0 x = (false, x) := by rw [vndLoop]

/-- Step equation for `vndLoop` at `fuel + 1`. -/
theorem vndLoop_succ [LT α] (f : X → α) (N : Fin m → X → X) (fuel : ℕ) (x : X) :
    vndLoop f N (fuel + 1) x =
      let r := vndSweep f N x
      if r.1 then vndLoop f N fuel r.2 else (true, r.2) := by rw [vndLoop]

/-- `vndLoop` preserves any feasibility invariant closed under all neighborhood operators. -/
theorem vndLoop_preserves [LT α] {Feas : X → Prop} {f : X → α} {N : Fin m → X → X}
    (hN : ∀ k : Fin m, ∀ y, Feas y → Feas (N k y)) :
    ∀ (fuel : ℕ) {x : X}, Feas x → Feas (vndLoop f N fuel x).2
  | 0, _, hx => hx
  | fuel + 1, x, hx => by
    rw [vndLoop_succ]; dsimp only
    have hr : Feas (vndSweep f N x).2 := vndSweep_preserves hx (fun k ↦ hN k x hx)
    split_ifs; exacts [vndLoop_preserves hN fuel hr, hr]

/-- `vndLoop` never worsens the objective value on a preorder. -/
theorem vndLoop_snd_le [Preorder α] (f : X → α) (N : Fin m → X → X) :
    ∀ (fuel : ℕ) (x : X), f (vndLoop f N fuel x).2 ≤ f x
  | 0, _ => le_rfl
  | fuel + 1, x => by
    rw [vndLoop_succ]; dsimp only
    split_ifs
    · exact le_trans (vndLoop_snd_le f N fuel _) (vndSweep_snd_le f N x)
    · exact vndSweep_snd_le f N x

/-- Whenever `vndLoop` signals convergence on a linear order, its output is a local minimum. -/
theorem vndLoop_isLocalMinimum_of_fst [LinearOrder α] {f : X → α} {N : Fin m → X → X} :
    ∀ {fuel : ℕ} {x : X}, (vndLoop f N fuel x).1 = true →
      IsLocalMinimum f N (vndLoop f N fuel x).2
  | 0, _, h => by simp at h
  | fuel + 1, x, h => by
    rw [vndLoop_succ] at h ⊢; dsimp only at h ⊢
    split_ifs at h ⊢ with hr
    · exact vndLoop_isLocalMinimum_of_fst h
    · have hfalse := Bool.eq_false_iff.mpr hr
      rw [vndSweep_snd_eq_of_fst_eq_false hfalse]
      exact vndSweep_fst_eq_false_iff_isLocalMinimum.mp hfalse

/-- Once `vndLoop` converges at `fuel`, increasing the fuel leaves its output unchanged. -/
theorem vndLoop_eq_of_le_of_fst [LT α] {f : X → α} {N : Fin m → X → X} :
    ∀ {fuel fuel' : ℕ} {x : X}, fuel ≤ fuel' → (vndLoop f N fuel x).1 = true →
      vndLoop f N fuel' x = vndLoop f N fuel x
  | 0, _, _, _, h => by simp at h
  | fuel + 1, fuel', x, hle, h => by
    obtain ⟨k, rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    rw [vndLoop_succ] at h; rw [vndLoop_succ, vndLoop_succ]; dsimp only at h ⊢
    split_ifs at h ⊢
    · exact vndLoop_eq_of_le_of_fst (by omega) h
    · rfl

private lemma vndLoop_converges_of_sublevel_ncard_le [Preorder α] {Feas : X → Prop} {f : X → α}
    {N : Fin m → X → X} (hFin : (f '' {y | Feas y}).Finite)
    (hN : ∀ k : Fin m, ∀ y, Feas y → Feas (N k y)) :
    ∀ (fuel : ℕ) {x : X}, Feas x →
      (f '' {y | Feas y ∧ f y ≤ f x}).ncard ≤ fuel → (vndLoop f N fuel x).1 = true
  | 0, x, hx, hcard => by
    have hSub : {y | Feas y ∧ f y ≤ f x} ⊆ {y | Feas y} := fun _ hy ↦ hy.1
    have hPos : 0 < (f '' {y | Feas y ∧ f y ≤ f x}).ncard :=
      (Set.ncard_pos (hFin.subset (Set.image_mono hSub))).mpr ⟨f x, x, ⟨hx, le_rfl⟩, rfl⟩
    omega
  | fuel + 1, x, hx, hcard => by
    rw [vndLoop_succ]; dsimp only
    split_ifs with hr
    · have hx' : Feas (vndSweep f N x).2 := vndSweep_preserves hx (fun k ↦ hN k x hx)
      have hlt := vndSweep_snd_lt_of_fst hr
      have hSub : {y | Feas y ∧ f y ≤ f x} ⊆ {y | Feas y} := fun _ hy ↦ hy.1
      have hSSub :
          f '' {y | Feas y ∧ f y ≤ f (vndSweep f N x).2} ⊂ f '' {y | Feas y ∧ f y ≤ f x} := by
        refine Set.ssubset_iff_subset_ne.mpr
          ⟨Set.image_mono fun _ hy ↦ ⟨hy.1, le_trans hy.2 (le_of_lt hlt)⟩, fun heq ↦ ?_⟩
        have hMem : f x ∈ f '' {y | Feas y ∧ f y ≤ f (vndSweep f N x).2} :=
          heq.symm ▸ ⟨x, ⟨hx, le_rfl⟩, rfl⟩
        rcases hMem with ⟨y, ⟨_, hy⟩, hfy⟩
        exact not_lt_of_ge (hfy ▸ hy) hlt
      have hCardLt := Set.ncard_lt_ncard hSSub (hFin.subset (Set.image_mono hSub))
      exact vndLoop_converges_of_sublevel_ncard_le hFin hN fuel hx' (by omega)
    · rfl

/-- If the feasible objective image `f '' {y | Feas y}` is finite, any fuel budget at least its
cardinality guarantees convergence of `vndLoop`. -/
theorem vndLoop_converges_of_ncard_le [Preorder α] {Feas : X → Prop} {f : X → α}
    {N : Fin m → X → X} (hFin : (f '' {y | Feas y}).Finite)
    (hN : ∀ k : Fin m, ∀ y, Feas y → Feas (N k y)) {fuel : ℕ} {x : X}
    (hx : Feas x) (hFuel : (f '' {y | Feas y}).ncard ≤ fuel) :
    (vndLoop f N fuel x).1 = true :=
  vndLoop_converges_of_sublevel_ncard_le hFin hN fuel hx <|
    le_trans (Set.ncard_le_ncard (Set.image_mono fun _ hy ↦ hy.1) hFin) hFuel

/-- Finite-image convergence theorem for VND: if the feasible objective image is finite and every
neighborhood operator preserves feasibility, then `vndLoop` converges in at most
`(f '' {y | Feas y}).ncard` steps to a feasible local minimum with objective at most `f x`. -/
theorem exists_vndLoop_converged_of_finite [LinearOrder α] {Feas : X → Prop} {f : X → α}
    {N : Fin m → X → X} (hFin : (f '' {y | Feas y}).Finite)
    (hN : ∀ k : Fin m, ∀ y, Feas y → Feas (N k y)) {x : X} (hx : Feas x) :
    ∃ fuel ≤ (f '' {y | Feas y}).ncard,
      (vndLoop f N fuel x).1 = true ∧ Feas (vndLoop f N fuel x).2 ∧
      f (vndLoop f N fuel x).2 ≤ f x ∧ IsLocalMinimum f N (vndLoop f N fuel x).2 := by
  refine ⟨(f '' {y | Feas y}).ncard, le_rfl, ?_⟩
  have hConv := vndLoop_converges_of_ncard_le hFin hN hx le_rfl
  exact ⟨hConv, vndLoop_preserves hN _ hx, vndLoop_snd_le f N _ x,
    vndLoop_isLocalMinimum_of_fst hConv⟩

end LocalMinimumAndVND

/-! ### General Variable Neighborhood Search -/

section GVNS

variable {X α : Type*} {m r : ℕ}

section GVNSLT

variable [LT α] (f : X → α) (shake : Fin m → X → X) (vnd : Fin r → X → X) (vndFuel : ℕ)

/-- One round of canonical General Variable Neighborhood Search at shaking neighborhood `k`:
perturbs `x` via `shake k`, intensifies with `vndLoop`, and accepts `(0, x₂)` if `f x₂ < f x`,
otherwise rejecting and returning `(k.1 + 1, x)`. -/
noncomputable def gvnsRound (k : Fin m) (x : X) : ℕ × X :=
  let x₁ := shake k x
  let x₂ := (vndLoop f vnd vndFuel x₁).2
  by classical exact if f x₂ < f x then (0, x₂) else (k.1 + 1, x)

/-- Definitional formula for `gvnsRound`. -/
theorem gvnsRound_def (k : Fin m) (x : X) :
    gvnsRound f shake vnd vndFuel k x =
      let x₁ := shake k x
      let x₂ := (vndLoop f vnd vndFuel x₁).2
      (by classical exact if f x₂ < f x then (0, x₂) else (k.1 + 1, x)) := by
  rw [gvnsRound]

section GVNSRoundLemmas

variable {f shake vnd vndFuel}

/-- When VND after `shake k` strictly improves `f x`, `gvnsRound` accepts `(0, x₂)`. -/
@[simp, grind =]
theorem gvnsRound_of_lt {k : Fin m} {x : X}
    (h : f (vndLoop f vnd vndFuel (shake k x)).2 < f x) :
    gvnsRound f shake vnd vndFuel k x = (0, (vndLoop f vnd vndFuel (shake k x)).2) := by
  classical simp [gvnsRound_def, h]

/-- When VND after `shake k` fails to improve `f x`, `gvnsRound` returns `(k.1 + 1, x)`. -/
@[simp, grind =]
theorem gvnsRound_of_not_lt {k : Fin m} {x : X}
    (h : ¬ f (vndLoop f vnd vndFuel (shake k x)).2 < f x) :
    gvnsRound f shake vnd vndFuel k x = (k.1 + 1, x) := by
  classical simp [gvnsRound_def, h]

/-- `gvnsRound` resets the shaking index to `0` iff VND after shaking strictly improves `f x`. -/
@[simp, grind =]
theorem gvnsRound_fst_eq_zero_iff {k : Fin m} {x : X} :
    (gvnsRound f shake vnd vndFuel k x).1 = 0 ↔
      f (vndLoop f vnd vndFuel (shake k x)).2 < f x := by
  classical
  rw [gvnsRound_def]
  dsimp only
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Whenever `gvnsRound` resets the shaking index to `0`, the objective strictly decreases. -/
theorem gvnsRound_snd_lt_of_fst_eq_zero {k : Fin m} {x : X}
    (h : (gvnsRound f shake vnd vndFuel k x).1 = 0) :
    f (gvnsRound f shake vnd vndFuel k x).2 < f x := by
  have hlt := gvnsRound_fst_eq_zero_iff.mp h
  simpa [gvnsRound_of_lt hlt] using hlt

/-- Whenever `gvnsRound` does not reset the shaking index to `0`, the incumbent `x` is kept. -/
theorem gvnsRound_snd_eq_of_fst_ne_zero {k : Fin m} {x : X}
    (h : (gvnsRound f shake vnd vndFuel k x).1 ≠ 0) :
    (gvnsRound f shake vnd vndFuel k x).2 = x := by
  have hnot : ¬ f (vndLoop f vnd vndFuel (shake k x)).2 < f x :=
    fun hlt ↦ h (gvnsRound_fst_eq_zero_iff.mpr hlt)
  simp [gvnsRound_of_not_lt hnot]

end GVNSRoundLemmas

/-- Fuel-bounded General Variable Neighborhood Search loop starting from shaking index `k`. -/
noncomputable def gvnsLoop : ℕ → ℕ → X → ℕ × X
  | 0, k, x => (k, x)
  | fuel + 1, k, x =>
    if hk : k < m then
      let res := gvnsRound f shake vnd vndFuel ⟨k, hk⟩ x
      gvnsLoop fuel res.1 res.2
    else
      (k, x)

@[simp, grind =]
theorem gvnsLoop_zero (k : ℕ) (x : X) :
    gvnsLoop f shake vnd vndFuel 0 k x = (k, x) := by rw [gvnsLoop]

/-- Step equation for `gvnsLoop` when the shaking index `k < m` is active. -/
theorem gvnsLoop_succ_of_lt (fuel : ℕ) {k : ℕ} (hk : k < m) (x : X) :
    gvnsLoop f shake vnd vndFuel (fuel + 1) k x =
      let res := gvnsRound f shake vnd vndFuel ⟨k, hk⟩ x
      gvnsLoop f shake vnd vndFuel fuel res.1 res.2 := by
  simp [gvnsLoop, hk]

/-- Once the shaking index reaches `m`, `gvnsLoop` terminates immediately. -/
theorem gvnsLoop_succ_of_ge (fuel : ℕ) {k : ℕ} (hk : m ≤ k) (x : X) :
    gvnsLoop f shake vnd vndFuel (fuel + 1) k x = (k, x) := by
  simp [gvnsLoop, not_lt.mpr hk]

/-- Run General Variable Neighborhood Search from `x`: first intensifies `x` with `vndLoop`,
then executes `gvnsLoop` for at most `maxRounds` rounds starting at shaking neighborhood `0`. -/
noncomputable def gvnsRun (maxRounds : ℕ) (x : X) : X :=
  (gvnsLoop f shake vnd vndFuel maxRounds 0 (vndLoop f vnd vndFuel x).2).2

/-- Definitional formula for `gvnsRun`. -/
theorem gvnsRun_def (maxRounds : ℕ) (x : X) :
    gvnsRun f shake vnd vndFuel maxRounds x =
      (gvnsLoop f shake vnd vndFuel maxRounds 0 (vndLoop f vnd vndFuel x).2).2 := by
  rw [gvnsRun]

@[simp, grind =]
theorem gvnsRun_zero (x : X) :
    gvnsRun f shake vnd vndFuel 0 x = (vndLoop f vnd vndFuel x).2 := by
  rw [gvnsRun_def, gvnsLoop_zero]

end GVNSLT

section GVNSPreserves

variable [LT α] {Feas : X → Prop} {f : X → α} {shake : Fin m → X → X}
  {vnd : Fin r → X → X} {vndFuel : ℕ}

/-- `gvnsRound` preserves any feasibility invariant closed under `shake k` at `x` and `vnd`. -/
theorem gvnsRound_preserves {k : Fin m} {x : X} (hx : Feas x) (hShake : Feas (shake k x))
    (hVnd : ∀ j : Fin r, ∀ y, Feas y → Feas (vnd j y)) :
    Feas (gvnsRound f shake vnd vndFuel k x).2 := by
  classical
  rw [gvnsRound_def]
  dsimp only
  split_ifs
  · exact vndLoop_preserves hVnd vndFuel hShake
  · exact hx

/-- `gvnsLoop` preserves any feasibility invariant closed under `shake` and `vnd`. -/
theorem gvnsLoop_preserves (hShake : ∀ j : Fin m, ∀ y, Feas y → Feas (shake j y))
    (hVnd : ∀ j : Fin r, ∀ y, Feas y → Feas (vnd j y)) :
    ∀ (fuel k : ℕ) {x : X}, Feas x → Feas (gvnsLoop f shake vnd vndFuel fuel k x).2
  | 0, _, _, hx => hx
  | fuel + 1, k, x, hx => by
    by_cases hk : k < m
    · rw [gvnsLoop_succ_of_lt f shake vnd vndFuel fuel hk x]
      exact gvnsLoop_preserves hShake hVnd fuel _
        (gvnsRound_preserves hx (hShake ⟨k, hk⟩ x hx) hVnd)
    · rw [gvnsLoop_succ_of_ge f shake vnd vndFuel fuel (not_lt.mp hk) x]; exact hx

/-- `gvnsRun` preserves any feasibility invariant closed under `shake` and `vnd`. -/
theorem gvnsRun_preserves {maxRounds : ℕ} {x : X}
    (hShake : ∀ j : Fin m, ∀ y, Feas y → Feas (shake j y))
    (hVnd : ∀ j : Fin r, ∀ y, Feas y → Feas (vnd j y)) (hx : Feas x) :
    Feas (gvnsRun f shake vnd vndFuel maxRounds x) :=
  gvnsLoop_preserves hShake hVnd maxRounds 0 (vndLoop_preserves hVnd vndFuel hx)

end GVNSPreserves

section GVNSPreorder

variable [Preorder α]

/-- `gvnsRound` never worsens the objective value on a preorder. -/
theorem gvnsRound_snd_le (f : X → α) (shake : Fin m → X → X) (vnd : Fin r → X → X)
    (vndFuel : ℕ) (k : Fin m) (x : X) :
    f (gvnsRound f shake vnd vndFuel k x).2 ≤ f x := by
  classical
  rw [gvnsRound_def]
  dsimp only
  split_ifs with h
  · exact le_of_lt h
  · exact le_rfl

/-- `gvnsLoop` never worsens the objective value on a preorder. -/
theorem gvnsLoop_snd_le (f : X → α) (shake : Fin m → X → X) (vnd : Fin r → X → X) (vndFuel : ℕ) :
    ∀ (fuel k : ℕ) (x : X), f (gvnsLoop f shake vnd vndFuel fuel k x).2 ≤ f x
  | 0, _, _ => le_rfl
  | fuel + 1, k, x => by
    by_cases hk : k < m
    · rw [gvnsLoop_succ_of_lt f shake vnd vndFuel fuel hk x]
      exact le_trans (gvnsLoop_snd_le f shake vnd vndFuel fuel _ _)
        (gvnsRound_snd_le f shake vnd vndFuel ⟨k, hk⟩ x)
    · rw [gvnsLoop_succ_of_ge f shake vnd vndFuel fuel (not_lt.mp hk) x]

/-- `gvnsRun` never worsens the objective value on a preorder. -/
theorem gvnsRun_obj_le (f : X → α) (shake : Fin m → X → X) (vnd : Fin r → X → X)
    (vndFuel maxRounds : ℕ) (x : X) :
    f (gvnsRun f shake vnd vndFuel maxRounds x) ≤ f x :=
  le_trans (gvnsLoop_snd_le f shake vnd vndFuel maxRounds 0 _) (vndLoop_snd_le f vnd vndFuel x)

/-- Dual-bound sandwich inequality for `gvnsRun`: for any lower bound `lb` valid on all feasible
solutions, the objective of `gvnsRun` lies in `[lb, f x]`. -/
theorem gvnsRun_sandwich {Feas : X → Prop} {f : X → α} {shake : Fin m → X → X}
    {vnd : Fin r → X → X} {vndFuel maxRounds : ℕ} {x : X} {lb : α}
    (hShake : ∀ j : Fin m, ∀ y, Feas y → Feas (shake j y))
    (hVnd : ∀ j : Fin r, ∀ y, Feas y → Feas (vnd j y))
    (hLb : ∀ y, Feas y → lb ≤ f y) (hx : Feas x) :
    lb ≤ f (gvnsRun f shake vnd vndFuel maxRounds x) ∧
      f (gvnsRun f shake vnd vndFuel maxRounds x) ≤ f x :=
  ⟨hLb _ (gvnsRun_preserves hShake hVnd hx), gvnsRun_obj_le f shake vnd vndFuel maxRounds x⟩

end GVNSPreorder

section GVNSLinearOrder

variable [LinearOrder α]

/-- On a linear order, `gvnsRound` achieves objective at most that of `shake k x`. -/
theorem gvnsRound_snd_le_shake (f : X → α) (shake : Fin m → X → X) (vnd : Fin r → X → X)
    (vndFuel : ℕ) (k : Fin m) (x : X) :
    f (gvnsRound f shake vnd vndFuel k x).2 ≤ f (shake k x) := by
  have hVndLe : f (vndLoop f vnd vndFuel (shake k x)).2 ≤ f (shake k x) :=
    vndLoop_snd_le f vnd vndFuel (shake k x)
  classical
  rw [gvnsRound_def]
  dsimp only
  split_ifs with h
  · exact hVndLe
  · exact le_trans (le_of_not_gt h) hVndLe

variable {Feas : X → Prop} {f : X → α} {shake : Fin m → X → X} {vnd : Fin r → X → X} {vndFuel : ℕ}

/-- If the inner `vndLoop` converges on every feasible state and `x` is already a `vnd`-local
minimum, then `gvnsRound` outputs a `vnd`-local minimum. -/
theorem gvnsRound_isLocalMinimum_of_converged {k : Fin m} {x : X}
    (hShake : Feas (shake k x)) (hConv : ∀ y, Feas y → (vndLoop f vnd vndFuel y).1 = true)
    (hMin : IsLocalMinimum f vnd x) :
    IsLocalMinimum f vnd (gvnsRound f shake vnd vndFuel k x).2 := by
  classical
  rw [gvnsRound_def]
  dsimp only
  split_ifs
  · exact vndLoop_isLocalMinimum_of_fst (hConv _ hShake)
  · exact hMin

/-- If the inner `vndLoop` converges on every feasible state, `gvnsLoop` preserves `vnd`-local
optimality. -/
theorem gvnsLoop_isLocalMinimum_of_converged (hShake : ∀ j : Fin m, ∀ y, Feas y → Feas (shake j y))
    (hVnd : ∀ j : Fin r, ∀ y, Feas y → Feas (vnd j y))
    (hConv : ∀ y, Feas y → (vndLoop f vnd vndFuel y).1 = true) :
    ∀ (fuel k : ℕ) {x : X}, Feas x → IsLocalMinimum f vnd x →
      IsLocalMinimum f vnd (gvnsLoop f shake vnd vndFuel fuel k x).2
  | 0, _, _, _, hMin => hMin
  | fuel + 1, k, x, hx, hMin => by
    by_cases hk : k < m
    · rw [gvnsLoop_succ_of_lt f shake vnd vndFuel fuel hk x]
      exact gvnsLoop_isLocalMinimum_of_converged hShake hVnd hConv fuel _
        (gvnsRound_preserves hx (hShake ⟨k, hk⟩ x hx) hVnd)
        (gvnsRound_isLocalMinimum_of_converged (hShake ⟨k, hk⟩ x hx) hConv hMin)
    · rw [gvnsLoop_succ_of_ge f shake vnd vndFuel fuel (not_lt.mp hk) x]; exact hMin

/-- If `vndLoop` converges on every feasible state, then `gvnsRun` outputs a `vnd`-local
minimum. -/
theorem gvnsRun_isLocalMinimum_of_converged {maxRounds : ℕ} {x : X}
    (hShake : ∀ j : Fin m, ∀ y, Feas y → Feas (shake j y))
    (hVnd : ∀ j : Fin r, ∀ y, Feas y → Feas (vnd j y))
    (hConv : ∀ y, Feas y → (vndLoop f vnd vndFuel y).1 = true) (hx : Feas x) :
    IsLocalMinimum f vnd (gvnsRun f shake vnd vndFuel maxRounds x) := by
  rw [gvnsRun_def]
  exact gvnsLoop_isLocalMinimum_of_converged hShake hVnd hConv maxRounds 0
    (vndLoop_preserves hVnd vndFuel hx) (vndLoop_isLocalMinimum_of_fst (hConv x hx))

/-- Finite-image corollary: if the feasible objective image is finite and `vndFuel` is at least its
cardinality, then `gvnsRun` outputs a `vnd`-local minimum. -/
theorem gvnsRun_isLocalMinimum_of_finite {maxRounds : ℕ} {x : X}
    (hFin : (f '' {y | Feas y}).Finite)
    (hShake : ∀ j : Fin m, ∀ y, Feas y → Feas (shake j y))
    (hVnd : ∀ j : Fin r, ∀ y, Feas y → Feas (vnd j y))
    (hFuel : (f '' {y | Feas y}).ncard ≤ vndFuel) (hx : Feas x) :
    IsLocalMinimum f vnd (gvnsRun f shake vnd vndFuel maxRounds x) :=
  gvnsRun_isLocalMinimum_of_converged hShake hVnd
    (fun _ hy ↦ vndLoop_converges_of_ncard_le hFin hVnd hy hFuel) hx

end GVNSLinearOrder

end GVNS

/-! ### Dual-bound optimality gap and reference objective ratio calculus -/

section DualBoundGapRatio

/-- Relative optimality gap `(z - lb) / lb` of an objective value `z` against a lower bound `lb`. -/
noncomputable def optimalityGap (z lb : ℝ) : ℝ := (z - lb) / lb

/-- Definitional formula for `optimalityGap`. -/
theorem optimalityGap_def (z lb : ℝ) : optimalityGap z lb = (z - lb) / lb := by rw [optimalityGap]

@[simp, grind =]
theorem optimalityGap_self (z : ℝ) : optimalityGap z z = 0 := by simp [optimalityGap_def]

/-- Equivalent ratio-minus-one form of `optimalityGap` for nonzero `lb`. -/
theorem optimalityGap_eq_div_sub_one {z lb : ℝ} (hlb : lb ≠ 0) :
    optimalityGap z lb = z / lb - 1 := by
  rw [optimalityGap_def, sub_div, div_self hlb]

/-- The relative optimality gap is nonnegative whenever `0 < lb ≤ z`. -/
theorem optimalityGap_nonneg {z lb : ℝ} (hlb : 0 < lb) (hle : lb ≤ z) :
    0 ≤ optimalityGap z lb :=
  div_nonneg (sub_nonneg.mpr hle) hlb.le

/-- Tightening the lower bound (`0 < lb ≤ zStar ≤ zAlg`) never increases the optimality gap. -/
theorem optimalityGap_le_of_le {zAlg zStar lb : ℝ}
    (hlb : 0 < lb) (h1 : lb ≤ zStar) (h2 : zStar ≤ zAlg) :
    optimalityGap zAlg zStar ≤ optimalityGap zAlg lb := by
  have hzStar : 0 < zStar := lt_of_lt_of_le hlb h1
  have hzAlg : 0 ≤ zAlg := le_trans hzStar.le h2
  rw [optimalityGap_eq_div_sub_one hzStar.ne', optimalityGap_eq_div_sub_one hlb.ne']
  exact sub_le_sub_right (div_le_div_of_nonneg_left hzAlg hlb h1) 1

/-- For a positive lower bound `lb`, `optimalityGap · lb` is monotone in the upper value. -/
theorem optimalityGap_mono_left {z₁ z₂ lb : ℝ} (hlb : 0 < lb) (h : z₁ ≤ z₂) :
    optimalityGap z₁ lb ≤ optimalityGap z₂ lb :=
  div_le_div_of_nonneg_right (sub_le_sub_right h lb) hlb.le

/-- Reference-to-algorithm objective ratio `zRef / zAlg`. -/
noncomputable def objectiveRatio (zRef zAlg : ℝ) : ℝ := zRef / zAlg

/-- Definitional formula for `objectiveRatio`. -/
theorem objectiveRatio_def (zRef zAlg : ℝ) :
    objectiveRatio zRef zAlg = zRef / zAlg := by rw [objectiveRatio]

@[simp, grind =]
theorem objectiveRatio_self {z : ℝ} (hz : z ≠ 0) : objectiveRatio z z = 1 := div_self hz

/-- For positive `zAlg`, `objectiveRatio zRef zAlg < 1` if and only if `zRef < zAlg`. -/
theorem objectiveRatio_lt_one_iff {zRef zAlg : ℝ} (hz : 0 < zAlg) :
    objectiveRatio zRef zAlg < 1 ↔ zRef < zAlg :=
  div_lt_one hz

/-- For positive `zAlg`, `1 < objectiveRatio zRef zAlg` if and only if `zAlg < zRef`. -/
theorem one_lt_objectiveRatio_iff {zRef zAlg : ℝ} (hz : 0 < zAlg) :
    1 < objectiveRatio zRef zAlg ↔ zAlg < zRef :=
  one_lt_div hz

/-- For positive `zAlg`, `objectiveRatio zRef zAlg ≤ 1` if and only if `zRef ≤ zAlg`. -/
theorem objectiveRatio_le_one_iff {zRef zAlg : ℝ} (hz : 0 < zAlg) :
    objectiveRatio zRef zAlg ≤ 1 ↔ zRef ≤ zAlg :=
  div_le_one hz

/-- For positive `zAlg`, `1 ≤ objectiveRatio zRef zAlg` if and only if `zAlg ≤ zRef`. -/
theorem one_le_objectiveRatio_iff {zRef zAlg : ℝ} (hz : 0 < zAlg) :
    1 ≤ objectiveRatio zRef zAlg ↔ zAlg ≤ zRef :=
  one_le_div hz

/-- Exact reciprocal bridge between `optimalityGap` and `objectiveRatio` for positive `lb` and
`zAlg`. -/
theorem optimalityGap_eq_inv_objectiveRatio_sub_one {zAlg lb : ℝ}
    (hlb : 0 < lb) (hz : 0 < zAlg) :
    optimalityGap zAlg lb = (objectiveRatio lb zAlg)⁻¹ - 1 := by
  rw [eq_sub_iff_add_eq]
  apply eq_inv_of_mul_eq_one_left
  rw [optimalityGap_eq_div_sub_one hlb.ne', sub_add_cancel, objectiveRatio_def,
    div_mul_div_cancel₀ hlb.ne', div_self hz.ne']

end DualBoundGapRatio

/-! ### Non-vacuity and separation checks on `Fin 3` -/

section Witnesses

private def witnessObj : Fin 3 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 1

private def witnessVnd : Fin 2 → Fin 3 → Fin 3
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨0, _⟩, ⟨2, _⟩ => 2
  | ⟨1, _⟩, _ => 2

private lemma isLocalMinimum_witnessVnd_first_zero :
    IsLocalMinimum witnessObj (fun _ : Fin 1 ↦ witnessVnd 0) 0 := by
  intro _
  change witnessObj 0 ≤ witnessObj (witnessVnd 0 0)
  decide

private lemma not_isLocalMinimum_witnessVnd_zero :
    ¬ IsLocalMinimum witnessObj witnessVnd 0 := by
  intro h
  have h1 := h 1
  simp [witnessObj, witnessVnd] at h1

private lemma isMinOn_witnessObj_two : IsMinOn witnessObj Set.univ 2 := by
  rintro ⟨y, hy⟩ _
  change witnessObj 2 ≤ witnessObj ⟨y, hy⟩
  match y with
  | 0 => simp [witnessObj]
  | 1 => simp [witnessObj]
  | 2 => simp [witnessObj]

private lemma isLocalMinimum_witnessVnd_two :
    IsLocalMinimum witnessObj witnessVnd 2 :=
  isLocalMinimum_of_isMinOn isMinOn_witnessObj_two (fun _ ↦ Set.mem_univ _)

private lemma vndSweep_witnessVnd_zero :
    vndSweep witnessObj witnessVnd 0 = (true, 2) := by
  rw [vndSweep_def, vndSweepFrom_of_lt witnessObj witnessVnd (by decide : 0 < 2)]
  dsimp only
  have h0 : (acceptIfBetter witnessObj (witnessVnd ⟨0, by decide⟩) 0).1 = false :=
    acceptIfBetter_fst_eq_false_iff.mpr (by decide)
  rw [h0]
  rw [vndSweepFrom_of_lt witnessObj witnessVnd (by decide : 1 < 2)]
  dsimp only
  have h1 : witnessObj (witnessVnd ⟨1, by decide⟩ 0) < witnessObj 0 := by decide
  have h1t : (acceptIfBetter witnessObj (witnessVnd ⟨1, by decide⟩) 0).1 = true :=
    acceptIfBetter_fst_eq_true_iff.mpr h1
  rw [h1t]
  exact Prod.ext h1t (acceptIfBetter_snd_of_lt h1)

private lemma vndSweep_witnessVnd_two :
    vndSweep witnessObj witnessVnd 2 = (false, 2) := by
  have hfalse : (vndSweep witnessObj witnessVnd 2).1 = false :=
    vndSweep_fst_eq_false_iff_isLocalMinimum.mpr isLocalMinimum_witnessVnd_two
  exact Prod.ext hfalse (vndSweep_snd_eq_of_fst_eq_false hfalse)

private lemma vndLoop_witnessVnd_zero :
    vndLoop witnessObj witnessVnd 2 0 = (true, 2) := by
  rw [vndLoop_succ, vndSweep_witnessVnd_zero]; dsimp only
  rw [vndLoop_succ, vndSweep_witnessVnd_two]; rfl

-- (a) VND escape on `Fin 3` from a single-neighborhood local minimum.
example :
    ∃ (f : Fin 3 → ℕ) (N : Fin 2 → Fin 3 → Fin 3) (x₀ : Fin 3),
      IsLocalMinimum f (fun _ : Fin 1 ↦ N 0) x₀ ∧
      ¬ IsLocalMinimum f N x₀ ∧
      (vndLoop f N 2 x₀).1 = true ∧
      IsLocalMinimum f N (vndLoop f N 2 x₀).2 ∧
      IsMinOn f Set.univ (vndLoop f N 2 x₀).2 ∧
      f (vndLoop f N 2 x₀).2 < f x₀ := by
  refine ⟨witnessObj, witnessVnd, 0, isLocalMinimum_witnessVnd_first_zero,
    not_isLocalMinimum_witnessVnd_zero, ?_, ?_, ?_, ?_⟩
  · simp [vndLoop_witnessVnd_zero]
  · simpa [vndLoop_witnessVnd_zero] using isLocalMinimum_witnessVnd_two
  · simpa [vndLoop_witnessVnd_zero] using isMinOn_witnessObj_two
  · rw [vndLoop_witnessVnd_zero]; decide

private def escapeShake : Fin 1 → Fin 3 → Fin 3
  | _, ⟨0, _⟩ => 1
  | _, ⟨1, _⟩ => 2
  | _, ⟨2, _⟩ => 2

private def escapeVnd : Fin 1 → Fin 3 → Fin 3
  | _, ⟨0, _⟩ => 0
  | _, ⟨1, _⟩ => 2
  | _, ⟨2, _⟩ => 2

private lemma isLocalMinimum_escapeVnd_zero : IsLocalMinimum witnessObj escapeVnd 0 := by
  intro _
  change witnessObj 0 ≤ witnessObj (escapeVnd 0 0)
  decide

private lemma isLocalMinimum_escapeVnd_two : IsLocalMinimum witnessObj escapeVnd 2 :=
  isLocalMinimum_of_isMinOn isMinOn_witnessObj_two (fun _ ↦ Set.mem_univ _)

private lemma vndSweep_escapeVnd_one : vndSweep witnessObj escapeVnd 1 = (true, 2) := by
  rw [vndSweep_def, vndSweepFrom_of_lt witnessObj escapeVnd (by decide : 0 < 1)]
  dsimp only
  have hlt : witnessObj (escapeVnd ⟨0, by decide⟩ 1) < witnessObj 1 := by decide
  have ht : (acceptIfBetter witnessObj (escapeVnd ⟨0, by decide⟩) 1).1 = true :=
    acceptIfBetter_fst_eq_true_iff.mpr hlt
  rw [ht]
  exact Prod.ext ht (acceptIfBetter_snd_of_lt hlt)

private lemma vndLoop_escapeVnd_one : vndLoop witnessObj escapeVnd 2 1 = (true, 2) := by
  rw [vndLoop_succ, vndSweep_escapeVnd_one]; dsimp only
  have hfalse : (vndSweep witnessObj escapeVnd 2).1 = false :=
    vndSweep_fst_eq_false_iff_isLocalMinimum.mpr isLocalMinimum_escapeVnd_two
  rw [vndLoop_succ]; dsimp only
  rw [hfalse]
  exact Prod.ext rfl (vndSweep_snd_eq_of_fst_eq_false hfalse)

-- (b) Canonical GVNS uphill-shake escape on `Fin 3` from a `vnd`-local minimum `x₀`.
example :
    ∃ (f : Fin 3 → ℕ) (shake : Fin 1 → Fin 3 → Fin 3) (vnd : Fin 1 → Fin 3 → Fin 3)
      (x₀ : Fin 3),
      IsLocalMinimum f vnd x₀ ∧
      f x₀ < f (shake 0 x₀) ∧
      gvnsRun f shake vnd 2 1 x₀ = 2 ∧
      IsMinOn f Set.univ (gvnsRun f shake vnd 2 1 x₀) ∧
      f (gvnsRun f shake vnd 2 1 x₀) < f x₀ := by
  have hvnd0 : (vndLoop witnessObj escapeVnd 2 0).2 = 0 := by
    have hsw : (vndSweep witnessObj escapeVnd 0).1 = false :=
      vndSweep_fst_eq_false_iff_isLocalMinimum.mpr isLocalMinimum_escapeVnd_zero
    rw [vndLoop_succ]; dsimp only
    rw [hsw]
    exact vndSweep_snd_eq_of_fst_eq_false hsw
  have hlt :
      witnessObj (vndLoop witnessObj escapeVnd 2 (escapeShake ⟨0, by decide⟩ 0)).2 <
        witnessObj 0 := by
    change witnessObj (vndLoop witnessObj escapeVnd 2 1).2 < witnessObj 0
    rw [vndLoop_escapeVnd_one]; decide
  have hround :
      gvnsRound witnessObj escapeShake escapeVnd 2 ⟨0, by decide⟩ 0 = (0, 2) := by
    rw [gvnsRound_of_lt hlt]
    change (0, (vndLoop witnessObj escapeVnd 2 1).2) = (0, 2)
    rw [vndLoop_escapeVnd_one]
  have hrun : gvnsRun witnessObj escapeShake escapeVnd 2 1 0 = 2 := by
    rw [gvnsRun_def, hvnd0, gvnsLoop_succ_of_lt _ _ _ _ 0 (by decide : 0 < 1) 0, hround,
      gvnsLoop_zero]
  refine ⟨witnessObj, escapeShake, escapeVnd, 0, isLocalMinimum_escapeVnd_zero,
    by decide, hrun, ?_, ?_⟩
  · simpa [hrun] using isMinOn_witnessObj_two
  · rw [hrun]; decide

private def rejectShake : Fin 2 → Fin 3 → Fin 3
  | _, _ => 1

private def rejectVnd : Fin 1 → Fin 3 → Fin 3
  | _, ⟨0, _⟩ => 0
  | _, ⟨1, _⟩ => 0
  | _, ⟨2, _⟩ => 2

private lemma vndLoop_rejectVnd_one : vndLoop witnessObj rejectVnd 2 1 = (true, 0) := by
  have hsw1 : vndSweep witnessObj rejectVnd 1 = (true, 0) := by
    rw [vndSweep_def, vndSweepFrom_of_lt witnessObj rejectVnd (by decide : 0 < 1)]
    dsimp only
    have hlt : witnessObj (rejectVnd ⟨0, by decide⟩ 1) < witnessObj 1 := by decide
    have ht : (acceptIfBetter witnessObj (rejectVnd ⟨0, by decide⟩) 1).1 = true :=
      acceptIfBetter_fst_eq_true_iff.mpr hlt
    rw [ht]
    exact Prod.ext ht (acceptIfBetter_snd_of_lt hlt)
  have hmin0 : IsLocalMinimum witnessObj rejectVnd 0 := by
    intro _
    change witnessObj 0 ≤ witnessObj (rejectVnd 0 0)
    decide
  have hsw0 : (vndSweep witnessObj rejectVnd 0).1 = false :=
    vndSweep_fst_eq_false_iff_isLocalMinimum.mpr hmin0
  rw [vndLoop_succ, hsw1]; dsimp only
  rw [vndLoop_succ]; dsimp only
  rw [hsw0]
  exact Prod.ext rfl (vndSweep_snd_eq_of_fst_eq_false hsw0)

-- (c) Non-improving `gvnsRound` rejection: `f x₂ < f (shake k x)` yet `¬ f x₂ < f x`.
example :
    ∃ (f : Fin 3 → ℕ) (shake : Fin 2 → Fin 3 → Fin 3) (vnd : Fin 1 → Fin 3 → Fin 3)
      (k : Fin 2) (x : Fin 3),
      let x₂ := (vndLoop f vnd 2 (shake k x)).2
      f x₂ < f (shake k x) ∧ ¬ f x₂ < f x ∧
        gvnsRound f shake vnd 2 k x = (k.1 + 1, x) := by
  refine ⟨witnessObj, rejectShake, rejectVnd, ⟨1, by decide⟩, 2, ?_, ?_, ?_⟩
  · change witnessObj (vndLoop witnessObj rejectVnd 2 1).2 < witnessObj 1
    rw [vndLoop_rejectVnd_one]; decide
  · change ¬ witnessObj (vndLoop witnessObj rejectVnd 2 1).2 < witnessObj 2
    rw [vndLoop_rejectVnd_one]; decide
  · apply gvnsRound_of_not_lt
    change ¬ witnessObj (vndLoop witnessObj rejectVnd 2 1).2 < witnessObj 2
    rw [vndLoop_rejectVnd_one]; decide

end Witnesses

end PaperLib.Optimization
