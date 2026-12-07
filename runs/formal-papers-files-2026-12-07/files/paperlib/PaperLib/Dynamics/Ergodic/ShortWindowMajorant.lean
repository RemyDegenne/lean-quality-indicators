module

public import PaperLib.Dynamics.NilfactorGowers.HypergraphTransference
public import PaperLib.NumberTheory.Sieve.MajorantMoment
public import PaperLib.NumberTheory.Sieve.ShiftCorrelation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short-Window Linear Forms Variance and Good Window Extraction

This module proves that on prime-length cyclic windows $\mathbb{Z}/N\mathbb{Z}$ of polylogarithmic
scale $(\log R)^{E_{\mathrm{win}}} \le N \le H$, the shifted Goldston–Yıldırım sieve majorant
`gyMajorant (16 * (2 * T) + 4) W N R (W * y₀ + b₀)` satisfies `HasGenLinearFormsCond D T L η` for
almost every window origin $y_0 \in [\mathrm{lo}, \mathrm{lo} + H)$, and extracts a window origin
simultaneously preserving `HasGenLinearFormsCond` and the lower density of a majorized function
family.

## Main declarations

* `Dynamics.abs_shortWindow_linearForms_avg_sub_one_le`: first-moment correlation asymptotic
  averaged over short-window origins $y_0 \in [\mathrm{lo}, \mathrm{lo} + H)$.
* `Dynamics.shortWindow_linearForms_variance_le`: second-moment variance bound via block-diagonal
  system doubling.
* `Dynamics.exists_good_shortWindow_gyMajorant`: Markov + Cauchy–Schwarz extraction of a good
  short window satisfying `HasGenLinearFormsCond` and preserving `zmodAvgGF`.
-/

public section

namespace Dynamics

open scoped BigOperators

/-! ### Section 1: Pairwise Uniformity on Prime Cyclic Windows and Singular-Series Moments -/

private def evalLinFormVal {D t N : ℕ} (c : Fin t → Fin D → ℤ)
    (x : Fin D → ZMod N) (i : Fin t) : ℤ :=
  ((∑ a : Fin D, (c i a : ZMod N) * x a).val : ℤ)

private lemma card_pair_eq_of_prime {D t L N : ℕ} [NeZero N] (hpN : N.Prime) (hLN : 2 * L ^ 2 < N)
    (c : Fin t → Fin D → ℤ) (hcL : ∀ r a, |c r a| ≤ L)
    (hlin : ∀ i j, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a)
    {i j : Fin t} (hij : i ≠ j) (u v : ZMod N) :
    ((Finset.univ.filter fun x : Fin D → ZMod N ↦
        (∑ a : Fin D, (c i a : ZMod N) * x a) = u ∧
        (∑ a : Fin D, (c j a : ZMod N) * x a) = v).card : ℝ) / ((N : ℝ) ^ D) =
      ((N : ℝ) ^ 2)⁻¹ := by
  let q : Fin t → ℤ := fun r ↦ if r = i then (u.val : ℤ) else if r = j then (v.val : ℤ) else 0
  have hbeta := localBetaPrime_pair (W := 1) c 0 1 q hpN hpN.not_dvd_one (hlin i j hij) hcL hLN
  rw [localBetaPrime_def, dite_eq_right hpN.ne_zero] at hbeta
  dsimp only at hbeta
  rw [← hbeta]
  have hset : (Finset.univ.filter fun x : Fin D → ZMod N ↦
      (∑ a : Fin D, (c i a : ZMod N) * x a) = u ∧
      (∑ a : Fin D, (c j a : ZMod N) * x a) = v) =
      (Finset.univ.filter fun x : Fin D → ZMod N ↦
        ∀ r ∈ ({i, j} : Finset (Fin t)),
          ((1 : ℕ) : ZMod N) * (∑ a : Fin D, (c r a : ZMod N) * x a) + ((0 : ℕ) : ZMod N) -
            ((1 : ℕ) : ZMod N) * ((1 : ℕ) : ZMod N) * (q r : ZMod N) = 0) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_one, one_mul, Nat.cast_zero,
      add_zero]
    have hqi : (q i : ZMod N) = u := by
      simp only [q, ↓reduceIte, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hqj : (q j : ZMod N) = v := by
      simp only [q, hij.symm, ↓reduceIte, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hqi, hqj, sub_eq_zero, sub_eq_zero]
  rw [hset]

private lemma sum_zmod_pair_eq {D t L N : ℕ} [NeZero N] (hpN : N.Prime) (hLN : 2 * L ^ 2 < N)
    (c : Fin t → Fin D → ℤ) (hcL : ∀ r a, |c r a| ≤ L)
    (hlin : ∀ i j, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a)
    {i j : Fin t} (hij : i ≠ j) (F : ZMod N × ZMod N → ℝ) :
    ((N : ℝ) ^ D)⁻¹ *
      (∑ x : Fin D → ZMod N,
        F (∑ a : Fin D, (c i a : ZMod N) * x a, ∑ a : Fin D, (c j a : ZMod N) * x a)) =
    ((N : ℝ) ^ 2)⁻¹ * ∑ uv : ZMod N × ZMod N, F uv := by
  have hND_ne : ((N : ℝ) ^ D) ≠ 0 := pow_ne_zero D (Nat.cast_ne_zero.mpr hpN.ne_zero)
  let g : (Fin D → ZMod N) → ZMod N × ZMod N := fun x ↦
    (∑ a : Fin D, (c i a : ZMod N) * x a, ∑ a : Fin D, (c j a : ZMod N) * x a)
  have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := g) (fun _ _ ↦ Finset.mem_univ _) (fun x ↦ F (g x))).symm
  change ((N : ℝ) ^ D)⁻¹ * ∑ x ∈ Finset.univ, F (g x) = _
  rw [hfib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun uv _ ↦ ?_
  have hconst : ∑ x ∈ Finset.univ.filter (fun x ↦ g x = uv), F (g x) =
      ((Finset.univ.filter (fun x ↦ g x = uv)).card : ℝ) * F uv := by
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2],
      Finset.sum_const, nsmul_eq_mul]
  have hcard : ((N : ℝ) ^ D)⁻¹ * ((Finset.univ.filter (fun x ↦ g x = uv)).card : ℝ) =
      ((N : ℝ) ^ 2)⁻¹ := by
    rw [inv_mul_eq_div]
    have h1 := card_pair_eq_of_prime hpN hLN c hcL hlin hij uv.1 uv.2
    have hset : Finset.univ.filter (fun x ↦ g x = uv) =
        Finset.univ.filter (fun x : Fin D → ZMod N ↦
          (∑ a : Fin D, (c i a : ZMod N) * x a) = uv.1 ∧
          (∑ a : Fin D, (c j a : ZMod N) * x a) = uv.2) := by
      ext x
      simp [g, Prod.ext_iff]
    rw [hset]
    exact h1
  rw [hconst, ← mul_assoc, hcard]

private lemma sum_biUnion_le_of_nonneg' {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert his]
    have hunion : ∑ x ∈ t i ∪ s.biUnion t, f x ≤
        (∑ x ∈ t i, f x) + ∑ x ∈ s.biUnion t, f x := by
      have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
      linarith
    linarith

private lemma card_diag_le {D t L N : ℕ} [NeZero N] (hpN : N.Prime) (hLN : 2 * L ^ 2 < N)
    (c : Fin t → Fin D → ℤ) (hcL : ∀ r a, |c r a| ≤ L)
    (hlin : ∀ i j, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a) :
    ((Finset.univ.filter fun x : Fin D → ZMod N ↦
        ¬ Function.Injective (evalLinFormVal c x)).card : ℝ) / ((N : ℝ) ^ D) ≤
      (t : ℝ) ^ 2 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hpN.pos
  let Off := (Finset.univ : Finset (Fin t)).offDiag
  let PairEq : Fin t × Fin t → Finset (Fin D → ZMod N) := fun ij ↦
    Finset.univ.filter fun x : Fin D → ZMod N ↦
      (∑ a : Fin D, (c ij.1 a : ZMod N) * x a) = (∑ a : Fin D, (c ij.2 a : ZMod N) * x a)
  have hsub : (Finset.univ.filter fun x : Fin D → ZMod N ↦
      ¬ Function.Injective (evalLinFormVal c x)) ⊆ Off.biUnion PairEq := by
    intro x hx
    have hnot := (Finset.mem_filter.mp hx).2
    unfold Function.Injective at hnot
    push Not at hnot
    obtain ⟨i, j, heq, hij⟩ := hnot
    refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_offDiag.mpr
      ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ZMod.val_injective N (Int.ofNat.inj heq)
  have hpair_card : ∀ ij ∈ Off, ((PairEq ij).card : ℝ) / ((N : ℝ) ^ D) = (N : ℝ)⁻¹ := by
    intro ij hij
    have hne : ij.1 ≠ ij.2 := (Finset.mem_offDiag.mp hij).2.2
    let F : ZMod N × ZMod N → ℝ := fun uv ↦ if uv.1 = uv.2 then 1 else 0
    have hlhs : ((PairEq ij).card : ℝ) / ((N : ℝ) ^ D) =
        ((N : ℝ) ^ D)⁻¹ * ∑ x : Fin D → ZMod N,
          F (∑ a : Fin D, (c ij.1 a : ZMod N) * x a, ∑ a : Fin D, (c ij.2 a : ZMod N) * x a) := by
      rw [div_eq_inv_mul]
      congr 1
      simp [PairEq, F]
    have hrhs : ∑ uv : ZMod N × ZMod N, F uv = (N : ℝ) := by
      rw [Fintype.sum_prod_type]
      simp [F, ZMod.card]
    rw [hlhs, sum_zmod_pair_eq hpN hLN c hcL hlin hne F, hrhs, sq]
    field_simp [hN_pos.ne']
  have hcard_le : ((Finset.univ.filter fun x : Fin D → ZMod N ↦
      ¬ Function.Injective (evalLinFormVal c x)).card : ℝ) ≤
      ∑ ij ∈ Off, ((PairEq ij).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hoff_le : (Off.card : ℝ) ≤ (t : ℝ) ^ 2 := by
    have hc : Off.card ≤ t ^ 2 := by
      have hsub_prod : Off ⊆ (Finset.univ : Finset (Fin t)) ×ˢ Finset.univ := fun _ _ ↦
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
      calc Off.card ≤ ((Finset.univ : Finset (Fin t)) ×ˢ Finset.univ).card :=
            Finset.card_le_card hsub_prod
        _ = t ^ 2 := by simp [sq]
    exact_mod_cast hc
  calc ((Finset.univ.filter fun x : Fin D → ZMod N ↦
          ¬ Function.Injective (evalLinFormVal c x)).card : ℝ) / ((N : ℝ) ^ D)
      ≤ (∑ ij ∈ Off, ((PairEq ij).card : ℝ)) / ((N : ℝ) ^ D) :=
        div_le_div_of_nonneg_right hcard_le (by positivity)
    _ = ∑ ij ∈ Off, (((PairEq ij).card : ℝ) / ((N : ℝ) ^ D)) := Finset.sum_div _ _ _
    _ = (Off.card : ℝ) * (N : ℝ)⁻¹ := by
        rw [Finset.sum_congr rfl hpair_card, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (t : ℝ) ^ 2 * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hoff_le (by positivity)
    _ = (t : ℝ) ^ 2 / (N : ℝ) := by rw [div_eq_mul_inv]

private lemma exp_sum_mul_le {ι : Type*} (s : Finset ι) (w y : ι → ℝ)
    (hw0 : ∀ j ∈ s, 0 ≤ w j) (hw1 : ∑ j ∈ s, w j = 1) :
    Real.exp (∑ j ∈ s, w j * y j) ≤ ∑ j ∈ s, w j * Real.exp (y j) := by
  set μ : ℝ := ∑ j ∈ s, w j * y j
  have hstep : ∀ j ∈ s, w j * (1 + y j - μ) ≤ (w j * Real.exp (y j)) * Real.exp (-μ) := by
    intro j hj
    have h1 : 1 + y j - μ ≤ Real.exp (y j) * Real.exp (-μ) := by
      have h2 := Real.add_one_le_exp (y j - μ)
      rw [sub_eq_add_neg, Real.exp_add] at h2
      linarith
    calc w j * (1 + y j - μ) ≤ w j * (Real.exp (y j) * Real.exp (-μ)) :=
          mul_le_mul_of_nonneg_left h1 (hw0 j hj)
      _ = (w j * Real.exp (y j)) * Real.exp (-μ) := by ring
  have hsum_lhs : ∑ j ∈ s, w j * (1 + y j - μ) = 1 := by
    have hrew : ∀ j, w j * (1 + y j - μ) = w j * (1 - μ) + w j * y j := fun _ ↦ by ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul, hw1]
    dsimp [μ]; ring
  have hsum := Finset.sum_le_sum hstep
  rw [hsum_lhs, ← Finset.sum_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_right hsum (Real.exp_pos μ).le
  rwa [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul

private lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 := Real.exp_bound (x := x) (n := 2) (by rw [abs_of_nonneg hx0]; exact hx1) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat, abs_of_nonneg hx0] at h1
  have h2 := (abs_sub_le_iff.mp h1).1
  have hsq : x ^ 2 ≤ x := by nlinarith
  nlinarith

private lemma sum_inv_sq_primesBelow_gt_le' {w : ℕ} (hw : 1 ≤ w) (N : ℕ) :
    ∑ p ∈ (Nat.primesBelow N).filter (w < ·), ((p : ℝ) ^ 2)⁻¹ ≤ (w : ℝ)⁻¹ := by
  set M := max N (w + 1)
  have hsub : (Nat.primesBelow N).filter (w < ·) ⊆ Finset.Ico (w + 1) M := by
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primesBelow, Finset.mem_Ico] at hp ⊢
    exact ⟨by omega, lt_of_lt_of_le hp.1.1 (le_max_left N (w + 1))⟩
  have hstep1 : ∑ p ∈ (Nat.primesBelow N).filter (w < ·), ((p : ℝ) ^ 2)⁻¹ ≤
      ∑ n ∈ Finset.Ico (w + 1) M, ((n : ℝ) ^ 2)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hstep2 : ∑ n ∈ Finset.Ico (w + 1) M, ((n : ℝ) ^ 2)⁻¹ ≤
      ∑ n ∈ Finset.Ico (w + 1) M, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn2 : 2 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsub1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
      linarith
    rw [inv_sub_inv hn1_pos.ne' hn_pos.ne', hsub1, one_div]
    exact inv_anti₀ (mul_pos hn1_pos hn_pos) (by nlinarith)
  have htel : ∀ k : ℕ, w + 1 ≤ k →
      ∑ n ∈ Finset.Ico (w + 1) k, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) =
        (w : ℝ)⁻¹ - ((k - 1 : ℕ) : ℝ)⁻¹ := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ih]
      have h1 : m + 1 - 1 = m := by omega
      have h2 : (m : ℝ) = ((m - 1 : ℕ) + 1 : ℕ) := by congr 1; omega
      have h3 : ((m - 1 : ℕ) : ℝ)⁻¹ - (((m - 1 : ℕ) + 1 : ℕ) : ℝ)⁻¹ =
          ((m - 1 : ℕ) : ℝ)⁻¹ - (m : ℝ)⁻¹ := by rw [← h2]
      rw [h1]; linarith
  have hM_ge : w + 1 ≤ M := le_max_right N (w + 1)
  have hinv_nn : (0 : ℝ) ≤ ((M - 1 : ℕ) : ℝ)⁻¹ := by positivity
  linarith [htel M hM_ge]

private lemma card_zmod_diff_dvd_le {N m : ℕ} [NeZero N] (hm : 2 ≤ m) :
    ((Finset.univ.filter fun uv : ZMod N × ZMod N ↦
        uv.1 ≠ uv.2 ∧ m ∣ ((uv.1.val : ℤ) - (uv.2.val : ℤ)).natAbs).card : ℝ) ≤
      2 * (N : ℝ) ^ 2 / (m : ℝ) := by
  have hm_pos : 0 < m := by omega
  let Full := Finset.univ.filter fun uv : ZMod N × ZMod N ↦
    uv.1 ≠ uv.2 ∧ m ∣ ((uv.1.val : ℤ) - (uv.2.val : ℤ)).natAbs
  let Half := Finset.univ.filter fun uv : ZMod N × ZMod N ↦
    uv.2.val < uv.1.val ∧ m ∣ (uv.1.val - uv.2.val)
  have hsub : Full ⊆ Half ∪ Half.image Prod.swap := by
    intro uv huv
    obtain ⟨hne, hdvd⟩ := (Finset.mem_filter.mp huv).2
    have hval_ne : uv.1.val ≠ uv.2.val := fun h ↦ hne (ZMod.val_injective N h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · refine Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨(uv.2, uv.1), ?_, rfl⟩))
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩
      have hnat : ((uv.1.val : ℤ) - (uv.2.val : ℤ)).natAbs = uv.2.val - uv.1.val := by omega
      rwa [← hnat]
    · refine Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, ?_⟩))
      have hnat : ((uv.1.val : ℤ) - (uv.2.val : ℤ)).natAbs = uv.1.val - uv.2.val := by omega
      rwa [← hnat]
  have hFull_le : Full.card ≤ 2 * Half.card := by
    calc Full.card ≤ (Half ∪ Half.image Prod.swap).card := Finset.card_le_card hsub
      _ ≤ Half.card + (Half.image Prod.swap).card := Finset.card_union_le _ _
      _ ≤ Half.card + Half.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * Half.card := (two_mul _).symm
  have hHalf_le : Half.card ≤ N * (N / m) := by
    let Tgt : Finset (ZMod N × ℕ) := (Finset.univ : Finset (ZMod N)) ×ˢ Finset.range (N / m)
    have hTgt_card : Tgt.card = N * (N / m) := by simp [Tgt, ZMod.card]
    rw [← hTgt_card]
    refine Finset.card_le_card_of_injOn (fun uv ↦ (uv.2, (uv.1.val - uv.2.val) / m - 1)) ?_ ?_
    · intro uv huv
      obtain ⟨hlt, hdvd⟩ := (Finset.mem_filter.mp huv).2
      have hd_pos : 0 < uv.1.val - uv.2.val := by omega
      have hd_lt : uv.1.val - uv.2.val < N := by have := ZMod.val_lt uv.1; omega
      have hq_pos : 1 ≤ (uv.1.val - uv.2.val) / m :=
        Nat.div_pos (Nat.le_of_dvd hd_pos hdvd) hm_pos
      have hq_le : (uv.1.val - uv.2.val) / m ≤ N / m := Nat.div_le_div_right hd_lt.le
      have hlt_div : (uv.1.val - uv.2.val) / m - 1 < N / m := by
        by_cases hNm : N / m = 0
        · exfalso
          have hN_lt_m : N < m := Nat.lt_of_div_eq_zero hm_pos hNm
          have hm_le_d : m ≤ uv.1.val - uv.2.val := Nat.le_of_dvd hd_pos hdvd
          omega
        · omega
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hlt_div⟩
    · intro uv₁ huv₁ uv₂ huv₂ heq
      obtain ⟨hlt₁, hdvd₁⟩ := (Finset.mem_filter.mp huv₁).2
      obtain ⟨hlt₂, hdvd₂⟩ := (Finset.mem_filter.mp huv₂).2
      have hv : uv₁.2 = uv₂.2 := (Prod.mk.inj heq).1
      have hq1 : 1 ≤ (uv₁.1.val - uv₁.2.val) / m :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hdvd₁) hm_pos
      have hq2 : 1 ≤ (uv₂.1.val - uv₂.2.val) / m :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hdvd₂) hm_pos
      have hq_eq : (uv₁.1.val - uv₁.2.val) / m = (uv₂.1.val - uv₂.2.val) / m := by
        have := (Prod.mk.inj heq).2; omega
      have hd_eq : uv₁.1.val - uv₁.2.val = uv₂.1.val - uv₂.2.val := by
        rw [← Nat.mul_div_cancel' hdvd₁, ← Nat.mul_div_cancel' hdvd₂, hq_eq]
      have hu_val : uv₁.1.val = uv₂.1.val := by
        have hv_val : uv₁.2.val = uv₂.2.val := congrArg ZMod.val hv
        omega
      exact Prod.ext (ZMod.val_injective N hu_val) hv
  have hdiv_le : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) :=
    (le_div_iff₀ (Nat.cast_pos.mpr hm_pos)).mpr (by exact_mod_cast Nat.div_mul_le_self N m)
  calc (Full.card : ℝ) ≤ ((2 * (N * (N / m)) : ℕ) : ℝ) := by
        exact_mod_cast hFull_le.trans (Nat.mul_le_mul_left 2 hHalf_le)
    _ = 2 * (N : ℝ) * ((N / m : ℕ) : ℝ) := by push_cast; ring
    _ ≤ 2 * (N : ℝ) * ((N : ℝ) / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv_le (by positivity)
    _ = 2 * (N : ℝ) ^ 2 / (m : ℝ) := by ring

private lemma shortWindow_singular_exp_avg_le {D T t L w N : ℕ} [NeZero N]
    (hpN : N.Prime) (hLN : 2 * L ^ 2 < N) (ht : t ≤ T) (hw1 : 1 ≤ w)
    (c : Fin t → Fin D → ℤ) (hcL : ∀ r a, |c r a| ≤ L)
    (hlin : ∀ i j, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a)
    {B : ℝ} (hB : 0 ≤ B) (hBw : (T : ℝ) ^ 2 * B ≤ (w : ℝ)) :
    ((N : ℝ) ^ D)⁻¹ *
      (∑ x : Fin D → ZMod N,
        (Real.exp (B * shiftSingularSum w (evalLinFormVal c x)) - 1)) ≤
      2 * (Real.exp (2 * (T : ℝ) ^ 2 * B / (w : ℝ)) - 1) := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw1
  have hrhs_nn : 0 ≤ 2 * (Real.exp (2 * (T : ℝ) ^ 2 * B / (w : ℝ)) - 1) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
  by_cases ht2 : t ≤ 1
  · have hzero : ∀ x : Fin D → ZMod N, shiftSingularSum w (evalLinFormVal c x) = 0 := fun x ↦ by
      rw [shiftSingularSum_def, shiftDiffPrimeSet_def]
      have hemp : (Finset.univ : Finset (Fin t)).offDiag = ∅ := by
        ext ij
        simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hne; exact hne (Fin.ext (by have := ij.1.isLt; have := ij.2.isLt; omega))
      simp [hemp]
    simp_rw [hzero, mul_zero, Real.exp_zero, sub_self, Finset.sum_const_zero, mul_zero]
    exact hrhs_nn
  · push Not at ht2
    let Off := (Finset.univ : Finset (Fin t)).offDiag
    set K : ℕ := Off.card
    have hK_pos : 0 < K := by
      refine Finset.card_pos.mpr ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
        fun h ↦ by have := Fin.mk.inj h; omega⟩
    have hK_le : (K : ℝ) ≤ (T : ℝ) ^ 2 := by
      have hc : K ≤ T ^ 2 := by
        have hsub_prod : Off ⊆ (Finset.univ : Finset (Fin t)) ×ˢ Finset.univ := fun _ _ ↦
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
        calc K ≤ ((Finset.univ : Finset (Fin t)) ×ˢ Finset.univ).card :=
              Finset.card_le_card hsub_prod
          _ = t * t := by simp
          _ ≤ T ^ 2 := by rw [sq]; exact Nat.mul_le_mul ht ht
      exact_mod_cast hc
    have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    set A : ℝ := (K : ℝ) * B
    have hA_nn : 0 ≤ A := by positivity
    have hA_le_T : A ≤ (T : ℝ) ^ 2 * B := mul_le_mul_of_nonneg_right hK_le hB
    have hA_le_w : A ≤ (w : ℝ) := hA_le_T.trans hBw
    let Q : (Fin D → ZMod N) → Fin t × Fin t → Finset ℕ := fun x ij ↦
      ((evalLinFormVal c x ij.1 - evalLinFormVal c x ij.2).natAbs.primeFactors).filter (w < ·)
    let P : Finset ℕ := (Nat.primesBelow N).filter (w < ·)
    have hQ_sub : ∀ x ij, Q x ij ⊆ P := by
      intro x ij p hp
      obtain ⟨hpf, hwp⟩ := Finset.mem_filter.mp hp
      have hp_prime := Nat.prime_of_mem_primeFactors hpf
      have hdvd := Nat.dvd_of_mem_primeFactors hpf
      have hne0 : (evalLinFormVal c x ij.1 - evalLinFormVal c x ij.2).natAbs ≠ 0 :=
        (Nat.mem_primeFactors.mp hpf).2.2
      have hltN : (evalLinFormVal c x ij.1 - evalLinFormVal c x ij.2).natAbs < N := by
        dsimp only [evalLinFormVal]
        have h1 := ZMod.val_lt (∑ a : Fin D, (c ij.1 a : ZMod N) * x a)
        have h2 := ZMod.val_lt (∑ a : Fin D, (c ij.2 a : ZMod N) * x a)
        omega
      have hp_lt_N : p < N :=
        lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hdvd) hltN
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨hp_lt_N, hp_prime⟩, hwp⟩
    have hjensen : ∀ x : Fin D → ZMod N,
        Real.exp (B * shiftSingularSum w (evalLinFormVal c x)) - 1 ≤
          (K : ℝ)⁻¹ * ∑ ij ∈ Off, (Real.exp (A * ∑ p ∈ Q x ij, (p : ℝ)⁻¹) - 1) := by
      intro x
      have hset_eq : shiftDiffPrimeSet w (evalLinFormVal c x) = Off.biUnion (Q x) := by
        ext p
        simp only [shiftDiffPrimeSet_def, Off, Q, Finset.mem_biUnion, Finset.mem_offDiag,
          Finset.mem_univ, true_and, Finset.mem_filter, Prod.exists]
        exact ⟨fun ⟨⟨i, j, hij, hp⟩, hw⟩ ↦ ⟨i, j, hij, hp, hw⟩,
          fun ⟨i, j, hij, hp, hw⟩ ↦ ⟨⟨i, j, hij, hp⟩, hw⟩⟩
      have hS_le : shiftSingularSum w (evalLinFormVal c x) ≤
          ∑ ij ∈ Off, ∑ p ∈ Q x ij, (p : ℝ)⁻¹ := by
        rw [shiftSingularSum_def, hset_eq]
        exact sum_biUnion_le_of_nonneg' Off (Q x) fun _ ↦ by positivity
      have hB_le : B * shiftSingularSum w (evalLinFormVal c x) ≤
          ∑ ij ∈ Off, (K : ℝ)⁻¹ * (A * ∑ p ∈ Q x ij, (p : ℝ)⁻¹) := by
        have hrew : ∑ ij ∈ Off, (K : ℝ)⁻¹ * (A * ∑ p ∈ Q x ij, (p : ℝ)⁻¹) =
            B * ∑ ij ∈ Off, ∑ p ∈ Q x ij, (p : ℝ)⁻¹ := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc, show (K : ℝ)⁻¹ * A = B by
            dsimp [A]; field_simp [hK_real_pos.ne']]
        rw [hrew]
        exact mul_le_mul_of_nonneg_left hS_le hB
      have hw_sum : ∑ _ij ∈ Off, (K : ℝ)⁻¹ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hK_real_pos.ne']
      have hexp_le := (Real.exp_le_exp.mpr hB_le).trans
        (exp_sum_mul_le Off (fun _ ↦ (K : ℝ)⁻¹) (fun ij ↦ A * ∑ p ∈ Q x ij, (p : ℝ)⁻¹)
          (fun _ _ ↦ by positivity) hw_sum)
      have hsub_eq : (∑ ij ∈ Off, (K : ℝ)⁻¹ * Real.exp (A * ∑ p ∈ Q x ij, (p : ℝ)⁻¹)) - 1 =
          (K : ℝ)⁻¹ * ∑ ij ∈ Off, (Real.exp (A * ∑ p ∈ Q x ij, (p : ℝ)⁻¹) - 1) := by
        rw [Finset.mul_sum]
        simp_rw [mul_sub, mul_one]
        rw [Finset.sum_sub_distrib, hw_sum]
      linarith
    have hpair_bound : ∀ ij ∈ Off,
        ((N : ℝ) ^ D)⁻¹ * ∑ x : Fin D → ZMod N,
          (Real.exp (A * ∑ p ∈ Q x ij, (p : ℝ)⁻¹) - 1) ≤
        2 * (Real.exp (2 * (T : ℝ) ^ 2 * B / (w : ℝ)) - 1) := by
      intro ij hij
      have hne_ij : ij.1 ≠ ij.2 := (Finset.mem_offDiag.mp hij).2.2
      have hpt_exp : ∀ x : Fin D → ZMod N,
          Real.exp (A * ∑ p ∈ Q x ij, (p : ℝ)⁻¹) - 1 ≤
          ∑ S ∈ P.powerset.erase ∅,
            (if S ⊆ Q x ij then (1 : ℝ) else 0) * ∏ p ∈ S, (2 * A * (p : ℝ)⁻¹) := by
        intro x
        have h1 : Real.exp (A * ∑ p ∈ Q x ij, (p : ℝ)⁻¹) ≤
            ∏ p ∈ Q x ij, (1 + 2 * A * (p : ℝ)⁻¹) := by
          rw [Finset.mul_sum, Real.exp_sum]
          refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun p hp ↦ ?_
          have hwp : (w : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
          have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans hw_pos hwp
          have hAp_le1 : A * (p : ℝ)⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one hp_pos]
            exact hA_le_w.trans hwp.le
          exact (exp_le_one_add_two_mul (by positivity) hAp_le1).trans_eq (by ring)
        have h2 : ∏ p ∈ Q x ij, (1 + 2 * A * (p : ℝ)⁻¹) - 1 =
            ∑ S ∈ (Q x ij).powerset.erase ∅, ∏ p ∈ S, (2 * A * (p : ℝ)⁻¹) := by
          have hexp_prod : ∏ p ∈ Q x ij, (1 + 2 * A * (p : ℝ)⁻¹) =
              ∑ S ∈ (Q x ij).powerset, ∏ p ∈ S, (2 * A * (p : ℝ)⁻¹) := by
            rw [Finset.prod_congr rfl fun p _ ↦ add_comm (1 : ℝ) _, Finset.prod_add]
            simp
          rw [hexp_prod, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset (Q x ij)),
            Finset.prod_empty, add_sub_cancel_left]
        have h3 : ∑ S ∈ (Q x ij).powerset.erase ∅, ∏ p ∈ S, (2 * A * (p : ℝ)⁻¹) ≤
            ∑ S ∈ P.powerset.erase ∅,
              (if S ⊆ Q x ij then (1 : ℝ) else 0) * ∏ p ∈ S, (2 * A * (p : ℝ)⁻¹) := by
          simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
          have hfilt_eq : (P.powerset.erase ∅).filter (fun S ↦ S ⊆ Q x ij) =
              (Q x ij).powerset.erase ∅ := by
            ext S
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset]
            exact ⟨fun ⟨⟨hne, _⟩, hSQ⟩ ↦ ⟨hne, hSQ⟩,
              fun ⟨hne, hSQ⟩ ↦ ⟨⟨hne, hSQ.trans (hQ_sub x ij)⟩, hSQ⟩⟩
          rw [hfilt_eq]
        linarith
      have hS_prob : ∀ S ∈ P.powerset.erase ∅,
          ((N : ℝ) ^ D)⁻¹ * (∑ x : Fin D → ZMod N, if S ⊆ Q x ij then (1 : ℝ) else 0) ≤
            2 * ∏ p ∈ S, (p : ℝ)⁻¹ := by
        intro S hS
        obtain ⟨hne_empty, hSP⟩ := Finset.mem_erase.mp hS
        have hSP' : S ⊆ P := Finset.mem_powerset.mp hSP
        have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_empty
        have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦
          (Nat.mem_primesBelow.mp (Finset.mem_filter.mp (hSP' hp)).1).2
        set mS : ℕ := ∏ p ∈ S, p
        have hmS_ge2 : 2 ≤ mS := by
          obtain ⟨p₀, hp₀⟩ := hS_ne
          dsimp only [mS]
          rw [← Finset.mul_prod_erase _ _ hp₀]
          have hp2 : 2 ≤ p₀ := (hS_prime p₀ hp₀).two_le
          have hrest : 1 ≤ ∏ p ∈ S.erase p₀, p :=
            Finset.prod_pos fun p hp ↦ (hS_prime p (Finset.mem_of_mem_erase hp)).pos
          nlinarith
        let Ind : ZMod N × ZMod N → ℝ := fun uv ↦
          if uv.1 ≠ uv.2 ∧ mS ∣ ((uv.1.val : ℤ) - (uv.2.val : ℤ)).natAbs then 1 else 0
        have himp : ∀ x : Fin D → ZMod N,
            (if S ⊆ Q x ij then (1 : ℝ) else 0) ≤
            Ind (∑ a : Fin D, (c ij.1 a : ZMod N) * x a,
              ∑ a : Fin D, (c ij.2 a : ZMod N) * x a) := by
          intro x
          split_ifs with hSQ
          · obtain ⟨p₀, hp₀⟩ := hS_ne
            have hp₀Q := (Finset.mem_filter.mp (hSQ hp₀)).1
            have hne_abs : (evalLinFormVal c x ij.1 - evalLinFormVal c x ij.2).natAbs ≠ 0 :=
              (Nat.mem_primeFactors.mp hp₀Q).2.2
            have huv_ne : (∑ a : Fin D, (c ij.1 a : ZMod N) * x a) ≠
                (∑ a : Fin D, (c ij.2 a : ZMod N) * x a) := by
              intro heq; apply hne_abs; simp [evalLinFormVal, heq]
            have hmS_dvd : mS ∣ (evalLinFormVal c x ij.1 - evalLinFormVal c x ij.2).natAbs := by
              have haux : ∀ T_set : Finset ℕ, (∀ p ∈ T_set, p.Prime) →
                  (∀ p ∈ T_set, p ∣ (evalLinFormVal c x ij.1 - evalLinFormVal c x ij.2).natAbs) →
                  (∏ p ∈ T_set, p) ∣
                    (evalLinFormVal c x ij.1 - evalLinFormVal c x ij.2).natAbs := by
                intro T_set
                classical
                induction T_set using Finset.induction_on with
                | empty => intros; simp
                | @insert p s hps ih =>
                  intro hpr hdvd_all
                  rw [Finset.prod_insert hps]
                  have hp_pr : p.Prime := hpr p (Finset.mem_insert_self p s)
                  have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
                    refine Nat.Coprime.prod_right fun q hq ↦
                      hp_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
                    have hq_pr : q.Prime := hpr q (Finset.mem_insert_of_mem hq)
                    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hd
                    exact hps (hpq ▸ hq)
                  exact hcop.mul_dvd_of_dvd_of_dvd
                    (hdvd_all p (Finset.mem_insert_self p s))
                    (ih (fun q hq ↦ hpr q (Finset.mem_insert_of_mem hq))
                      (fun q hq ↦ hdvd_all q (Finset.mem_insert_of_mem hq)))
              exact haux S hS_prime fun p hp ↦
                Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (hSQ hp)).1
            dsimp only [Ind]
            dsimp only [evalLinFormVal] at hmS_dvd
            split_ifs with hcond
            · exact le_rfl
            · exact (hcond ⟨huv_ne, hmS_dvd⟩).elim
          · dsimp only [Ind]; split_ifs <;> norm_num
        calc ((N : ℝ) ^ D)⁻¹ * (∑ x : Fin D → ZMod N, if S ⊆ Q x ij then (1 : ℝ) else 0)
            ≤ ((N : ℝ) ^ D)⁻¹ * ∑ x : Fin D → ZMod N,
                Ind (∑ a : Fin D, (c ij.1 a : ZMod N) * x a,
                  ∑ a : Fin D, (c ij.2 a : ZMod N) * x a) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ himp x) (by positivity)
          _ = ((N : ℝ) ^ 2)⁻¹ * ∑ uv : ZMod N × ZMod N, Ind uv :=
              sum_zmod_pair_eq hpN hLN c hcL hlin hne_ij Ind
          _ = ((N : ℝ) ^ 2)⁻¹ * ((Finset.univ.filter fun uv : ZMod N × ZMod N ↦
                uv.1 ≠ uv.2 ∧ mS ∣ ((uv.1.val : ℤ) - (uv.2.val : ℤ)).natAbs).card : ℝ) := by
              simp [Ind]
          _ ≤ ((N : ℝ) ^ 2)⁻¹ * (2 * (N : ℝ) ^ 2 / (mS : ℝ)) :=
              mul_le_mul_of_nonneg_left (card_zmod_diff_dvd_le hmS_ge2) (by positivity)
          _ = 2 * (mS : ℝ)⁻¹ := by
              have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpN.ne_zero
              field_simp [hN_ne]
          _ = 2 * ∏ p ∈ S, (p : ℝ)⁻¹ := by
              dsimp [mS]; rw [Nat.cast_prod, Finset.prod_inv_distrib]
      calc ((N : ℝ) ^ D)⁻¹ * ∑ x : Fin D → ZMod N,
              (Real.exp (A * ∑ p ∈ Q x ij, (p : ℝ)⁻¹) - 1)
          ≤ ((N : ℝ) ^ D)⁻¹ * ∑ x : Fin D → ZMod N,
              ∑ S ∈ P.powerset.erase ∅,
                (if S ⊆ Q x ij then (1 : ℝ) else 0) * ∏ p ∈ S, (2 * A * (p : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hpt_exp x) (by positivity)
        _ = ∑ S ∈ P.powerset.erase ∅,
              (((N : ℝ) ^ D)⁻¹ * ∑ x : Fin D → ZMod N, if S ⊆ Q x ij then (1 : ℝ) else 0) *
                ∏ p ∈ S, (2 * A * (p : ℝ)⁻¹) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [← Finset.sum_mul, mul_assoc]
        _ ≤ ∑ S ∈ P.powerset.erase ∅,
              (2 * ∏ p ∈ S, (p : ℝ)⁻¹) * ∏ p ∈ S, (2 * A * (p : ℝ)⁻¹) := by
            refine Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_right (hS_prob S hS) ?_
            exact Finset.prod_nonneg fun _ _ ↦ by positivity
        _ = 2 * (∏ p ∈ P, (1 + 2 * A * ((p : ℝ) ^ 2)⁻¹) - 1) := by
            have hmerge : ∀ S ∈ P.powerset.erase ∅,
                (2 * ∏ p ∈ S, (p : ℝ)⁻¹) * (∏ p ∈ S, (2 * A * (p : ℝ)⁻¹)) =
                  2 * ∏ p ∈ S, (2 * A * ((p : ℝ) ^ 2)⁻¹) := fun S _ ↦ by
              rw [mul_assoc, ← Finset.prod_mul_distrib]
              congr 1; refine Finset.prod_congr rfl fun p _ ↦ by ring
            rw [Finset.sum_congr rfl hmerge, ← Finset.mul_sum]
            congr 1
            have hexp_prod : ∏ p ∈ P, (1 + 2 * A * ((p : ℝ) ^ 2)⁻¹) =
                ∑ S ∈ P.powerset, ∏ p ∈ S, (2 * A * ((p : ℝ) ^ 2)⁻¹) := by
              rw [Finset.prod_congr rfl fun p _ ↦ add_comm (1 : ℝ) _, Finset.prod_add]
              simp
            rw [hexp_prod, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset P),
              Finset.prod_empty, add_sub_cancel_left]
        _ ≤ 2 * (Real.exp (2 * A * ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹) - 1) := by
            refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ 1) (by norm_num)
            rw [Finset.mul_sum, Real.exp_sum]
            exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p _ ↦ by
              linarith [Real.add_one_le_exp (2 * A * ((p : ℝ) ^ 2)⁻¹)]
        _ ≤ 2 * (Real.exp (2 * (T : ℝ) ^ 2 * B / (w : ℝ)) - 1) := by
            refine mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
              (by norm_num)
            calc 2 * A * ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹
                ≤ 2 * A * (w : ℝ)⁻¹ :=
                  mul_le_mul_of_nonneg_left (sum_inv_sq_primesBelow_gt_le' hw1 N) (by positivity)
              _ ≤ 2 * ((T : ℝ) ^ 2 * B) * (w : ℝ)⁻¹ :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = 2 * (T : ℝ) ^ 2 * B / (w : ℝ) := by ring
    calc ((N : ℝ) ^ D)⁻¹ * ∑ x : Fin D → ZMod N,
            (Real.exp (B * shiftSingularSum w (evalLinFormVal c x)) - 1)
        ≤ ((N : ℝ) ^ D)⁻¹ * ∑ x : Fin D → ZMod N,
            ((K : ℝ)⁻¹ * ∑ ij ∈ Off, (Real.exp (A * ∑ p ∈ Q x ij, (p : ℝ)⁻¹) - 1)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hjensen x) (by positivity)
      _ = (K : ℝ)⁻¹ * ∑ ij ∈ Off,
            (((N : ℝ) ^ D)⁻¹ * ∑ x : Fin D → ZMod N,
              (Real.exp (A * ∑ p ∈ Q x ij, (p : ℝ)⁻¹) - 1)) := by
          rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, mul_comm ((N : ℝ) ^ D)⁻¹,
            mul_assoc, Finset.mul_sum]
      _ ≤ (K : ℝ)⁻¹ * ∑ _ij ∈ Off, (2 * (Real.exp (2 * (T : ℝ) ^ 2 * B / (w : ℝ)) - 1)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpair_bound) (by positivity)
      _ = 2 * (Real.exp (2 * (T : ℝ) ^ 2 * B / (w : ℝ)) - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hK_real_pos.ne',
            one_mul]

/-! ### Section 2: First-Moment Short-Window Correlation Asymptotic -/

private lemma prod_le_one_add_sum_pow {t K : ℕ} (ht : t ≤ K) {a : Fin t → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    (∏ i : Fin t, a i) ≤ 1 + (t : ℝ) + ∑ i : Fin t, (a i) ^ K := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  · have hne : (Finset.univ : Finset (Fin t)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero ht0⟩⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ a hne
    have hprod_le : (∏ i : Fin t, a i) ≤ (a i₀) ^ t := by
      calc ∏ i : Fin t, a i ≤ ∏ _i : Fin t, a i₀ :=
            Finset.prod_le_prod₀ (fun i _ ↦ ha i) fun i _ ↦ hi₀ i (Finset.mem_univ i)
        _ = (a i₀) ^ t := by simp
    have hpow_le : ∀ i : Fin t, (a i) ^ t ≤ 1 + (a i) ^ K := fun i ↦ by
      by_cases h1 : a i ≤ 1
      · have hle1 : (a i) ^ t ≤ 1 := pow_le_one₀ (ha i) h1
        have hnn : 0 ≤ (a i) ^ K := pow_nonneg (ha i) K
        linarith
      · have hge1 : 1 ≤ a i := le_of_not_ge h1
        have hleK : (a i) ^ t ≤ (a i) ^ K := pow_le_pow_right₀ hge1 ht
        linarith
    have hsingle : (a i₀) ^ t ≤ ∑ i : Fin t, (1 + (a i) ^ K) :=
      (hpow_le i₀).trans (Finset.single_le_sum (f := fun i : Fin t ↦ 1 + (a i) ^ K)
        (fun i _ ↦ add_nonneg zero_le_one (pow_nonneg (ha i) K)) (Finset.mem_univ i₀))
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hsingle
    linarith

/-- First-moment short-window correlation theorem: averaging over short-window origins
$y_0 \in [\mathrm{lo}, \mathrm{lo} + H)$ on a prime cyclic group $\mathbb{Z}/N\mathbb{Z}$ with
$2 L^2 < N$, $(\log R)^{2 T + 4^{2 T} + 1} \le N \le H$, and $H \ge R^{8 T + 1}$, every admissible
linear-form system of size $t' \le 2 T$ has correlation within $\varepsilon$ of $1$. -/
theorem abs_shortWindow_linearForms_avg_sub_one_le (T L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let m : ℕ := 16 * (2 * T) + 4
    let E_win : ℕ := 2 * T + 4 ^ (2 * T) + 1
    ∃ w₀ : ℕ, ∀ w ≥ w₀, ∀ {W : ℕ}, 1 ≤ W → (∀ p, p.Prime → p ≤ w → p ∣ W) →
      ∃ R₀ : ℕ, ∀ {R N b₀ H : ℕ} [NeZero N], R₀ ≤ R → N.Prime → 2 * L ^ 2 < N →
        (Real.log (R : ℝ)) ^ E_win ≤ (N : ℝ) → N ≤ H → R ^ (4 * (2 * T) + 1) ≤ H →
        1 ≤ b₀ → Nat.Coprime b₀ W →
        ∀ (lo D' t' : ℕ), t' ≤ 2 * T → ∀ (c' : Fin t' → Fin D' → ℤ),
          (∀ i, ∃ a, c' i a ≠ 0) →
          (∀ i a, |c' i a| ≤ L) →
          (∀ i j, i ≠ j → ∃ a b, c' i a * c' j b ≠ c' i b * c' j a) →
          |(H : ℝ)⁻¹ *
            (∑ y₀ ∈ Finset.Ico lo (lo + H),
              (∑ x : Fin D' → ZMod N,
                ∏ i : Fin t', gyMajorant m W N R (W * y₀ + b₀)
                  (∑ a : Fin D', (c' i a : ZMod N) * x a)) / ((N : ℝ) ^ D')) - 1| ≤ ε := by
  intro m_let E_let
  obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, m = 16 * (2 * T) + 4 := ⟨_, rfl⟩
  obtain ⟨E_win, hE_eq⟩ : ∃ E_win : ℕ, E_win = 2 * T + 4 ^ (2 * T) + 1 := ⟨_, rfl⟩
  dsimp only [m_let, E_let]
  rw [← hm_eq, ← hE_eq]
  set T₂ : ℕ := 2 * T
  obtain ⟨B_T, C_T, hBT_pos, hCT_pos, hshift⟩ := abs_shiftBoxAvg_gyMajorantInt_sub_one_le T₂
  obtain ⟨C_mom, hCmom_pos, hmom⟩ := sum_pow_gyMajorantInt_le T₂
  let ε_corr : ℝ := ε / 12
  have hε_corr : 0 < ε_corr := by positivity
  obtain ⟨w_corr, hw_corr⟩ := hshift hε_corr
  let δ_sing : ℝ := min (1 / 2) (ε / (16 * C_T))
  have hδ_sing_pos : 0 < δ_sing := lt_min (by norm_num) (by positivity)
  obtain ⟨w_sing, hw_sing⟩ := exists_nat_gt
    (max ((T₂ : ℝ) ^ 2 * B_T) (2 * (T₂ : ℝ) ^ 2 * B_T / δ_sing))
  refine ⟨max (max 1 w_corr) w_sing, fun w hw {W} hW1 hW_dvd ↦ ?_⟩
  have hw1 : 1 ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hw
  have hw_c : w_corr ≤ w := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hw
  have hw_s : w_sing ≤ w := le_trans (le_max_right _ _) hw
  have hw_gt : max ((T₂ : ℝ) ^ 2 * B_T) (2 * (T₂ : ℝ) ^ 2 * B_T / δ_sing) < (w : ℝ) :=
    lt_of_lt_of_le hw_sing (Nat.cast_le.mpr hw_s)
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw1
  have hTB_le_w : (T₂ : ℝ) ^ 2 * B_T ≤ (w : ℝ) := (le_max_left _ _).trans hw_gt.le
  have h2TB_div_w : 2 * (T₂ : ℝ) ^ 2 * B_T / (w : ℝ) ≤ δ_sing := by
    have hlt : 2 * (T₂ : ℝ) ^ 2 * B_T / δ_sing < (w : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hw_gt
    rw [div_le_iff₀ hw_pos]
    have hmul := (div_lt_iff₀ hδ_sing_pos).mp hlt
    linarith
  obtain ⟨R_corr, hR_corr⟩ := hw_corr w hw_c hW1 hW_dvd
  rw [← hm_eq] at hR_corr
  obtain ⟨C_diag, hCdiag_eq⟩ : ∃ C_diag : ℝ,
    C_diag = ((T₂ : ℝ) ^ 2 + 1) * (2 + (T₂ : ℝ) + 2 * (T₂ : ℝ) * C_mom) := ⟨_, rfl⟩
  have hCdiag_pos : 0 < C_diag := by rw [hCdiag_eq]; positivity
  have hlog_tend := Filter.Tendsto.comp Real.tendsto_log_atTop tendsto_natCast_atTop_atTop
  obtain ⟨R_diag, hR_diag⟩ := Filter.eventually_atTop.mp
    (hlog_tend.eventually_ge_atTop (max 1 (2 * C_diag / ε)))
  refine ⟨max (max 2 R_corr) R_diag,
    fun {R N b₀ H} _ hR hpN hLN hNR hNH hRH hb₀1 hbW lo D' t' ht' c' _ hc'L hlin' ↦ ?_⟩
  have hR2 : 2 ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hR_c : R_corr ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hR_d : R_diag ≤ R := le_trans (le_max_right _ _) hR
  have hLr_ge : max 1 (2 * C_diag / ε) ≤ Real.log (R : ℝ) := hR_diag R hR_d
  set Lr : ℝ := Real.log (R : ℝ)
  have hLr_ge1 : 1 ≤ Lr := (le_max_left _ _).trans hLr_ge
  have hLr_pos : 0 < Lr := lt_of_lt_of_le zero_lt_one hLr_ge1
  have hLr_diag : 2 * C_diag / ε ≤ Lr := (le_max_right _ _).trans hLr_ge
  have hH1 : 1 ≤ H := le_trans (Nat.one_le_pow _ _ (by omega)) hRH
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH1
  have hND_pos : (0 : ℝ) < (N : ℝ) ^ D' := pow_pos (Nat.cast_pos.mpr hpN.pos) D'
  have hm1 : 1 ≤ m := by omega
  let J : (Fin D' → ZMod N) → ℝ := fun x ↦
    (H : ℝ)⁻¹ * ∑ y₀ ∈ Finset.Ico lo (lo + H),
      ∏ i : Fin t', gyMajorantInt m W R
        ((W : ℤ) * ((y₀ : ℤ) + evalLinFormVal c' x i) + (b₀ : ℤ))
  have hswap : (H : ℝ)⁻¹ *
      (∑ y₀ ∈ Finset.Ico lo (lo + H),
        (∑ x : Fin D' → ZMod N,
          ∏ i : Fin t', gyMajorant m W N R (W * y₀ + b₀)
            (∑ a : Fin D', (c' i a : ZMod N) * x a)) / ((N : ℝ) ^ D')) - 1 =
      ((N : ℝ) ^ D')⁻¹ * ∑ x : Fin D' → ZMod N, (J x - 1) := by
    have hmaj_eq : ∀ (y₀ : ℕ) (x : Fin D' → ZMod N) (i : Fin t'),
        gyMajorant m W N R (W * y₀ + b₀) (∑ a : Fin D', (c' i a : ZMod N) * x a) =
          gyMajorantInt m W R ((W : ℤ) * ((y₀ : ℤ) + evalLinFormVal c' x i) + (b₀ : ℤ)) := by
      intro y₀ x i
      rw [gyMajorant_eq_gyMajorantInt hm1 hR2 (by omega)]
      congr 1; dsimp [evalLinFormVal]; ring
    simp_rw [hmaj_eq, div_eq_inv_mul ((∑ x : Fin D' → ZMod N, _) : ℝ)]
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (H : ℝ)⁻¹, mul_assoc, Finset.sum_comm,
      Finset.mul_sum]
    have hsum1 : ((N : ℝ) ^ D')⁻¹ * ∑ _x : Fin D' → ZMod N, (1 : ℝ) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_pow, inv_mul_cancel₀ hND_pos.ne']
    rw [Finset.sum_sub_distrib, mul_sub, hsum1]
  rw [hswap]
  let Good := Finset.univ.filter fun x : Fin D' → ZMod N ↦ Function.Injective (evalLinFormVal c' x)
  let Diag := Finset.univ.filter fun x : Fin D' → ZMod N ↦
    ¬ Function.Injective (evalLinFormVal c' x)
  have hpart : |((N : ℝ) ^ D')⁻¹ * ∑ x : Fin D' → ZMod N, (J x - 1)| ≤
      ((N : ℝ) ^ D')⁻¹ * (∑ x ∈ Good, |J x - 1|) +
      ((N : ℝ) ^ D')⁻¹ * (∑ x ∈ Diag, |J x - 1|) := by
    rw [← mul_add, abs_mul, abs_of_pos (inv_pos.mpr hND_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Fin D' → ZMod N ↦ Function.Injective (evalLinFormVal c' x))]
    exact (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _)
      (Finset.abs_sum_le_sum_abs _ _))
  -- 1. Off-diagonal (`Good`) bound: `≤ ε / 2`.
  have hgood_bound : ((N : ℝ) ^ D')⁻¹ * (∑ x ∈ Good, |J x - 1|) ≤ ε / 2 := by
    have hpt : ∀ x ∈ Good, |J x - 1| ≤
        ε_corr * Real.exp (B_T * shiftSingularSum w (evalLinFormVal c' x)) +
          C_T * (Real.exp (B_T * shiftSingularSum w (evalLinFormVal c' x)) - 1) :=
      fun x hx ↦ hR_corr hR_c hRH hbW lo ht' (Finset.mem_filter.mp hx).2
    have hsub_univ : ∑ x ∈ Good,
        (ε_corr * Real.exp (B_T * shiftSingularSum w (evalLinFormVal c' x)) +
          C_T * (Real.exp (B_T * shiftSingularSum w (evalLinFormVal c' x)) - 1)) ≤
        ∑ x : Fin D' → ZMod N,
          (ε_corr * Real.exp (B_T * shiftSingularSum w (evalLinFormVal c' x)) +
            C_T * (Real.exp (B_T * shiftSingularSum w (evalLinFormVal c' x)) - 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦ by
        have hnn := shiftSingularSum_nonneg w (evalLinFormVal c' x)
        have hexp1 : 1 ≤ Real.exp (B_T * shiftSingularSum w (evalLinFormVal c' x)) :=
          Real.one_le_exp (mul_nonneg hBT_pos.le hnn)
        have hsub0 : 0 ≤ Real.exp (B_T * shiftSingularSum w (evalLinFormVal c' x)) - 1 := by
          linarith
        positivity
    have hsing := shortWindow_singular_exp_avg_le hpN hLN ht' hw1 c' hc'L hlin' hBT_pos.le
      hTB_le_w
    have hexp_δ : Real.exp (2 * (T₂ : ℝ) ^ 2 * B_T / (w : ℝ)) - 1 ≤ 2 * δ_sing := by
      have hle : 2 * (T₂ : ℝ) ^ 2 * B_T / (w : ℝ) ≤ δ_sing := h2TB_div_w
      have h1 : 2 * (T₂ : ℝ) ^ 2 * B_T / (w : ℝ) ≤ 1 :=
        hle.trans ((min_le_left _ _).trans (by norm_num))
      have h2 := exp_le_one_add_two_mul (by positivity) h1
      linarith
    have hsing_le : ((N : ℝ) ^ D')⁻¹ * ∑ x : Fin D' → ZMod N,
        (Real.exp (B_T * shiftSingularSum w (evalLinFormVal c' x)) - 1) ≤ 4 * δ_sing :=
      hsing.trans (by linarith)
    have hexp_avg_le : ((N : ℝ) ^ D')⁻¹ * ∑ x : Fin D' → ZMod N,
        Real.exp (B_T * shiftSingularSum w (evalLinFormVal c' x)) ≤ 3 := by
      have hid : ((N : ℝ) ^ D')⁻¹ * ∑ x : Fin D' → ZMod N,
          Real.exp (B_T * shiftSingularSum w (evalLinFormVal c' x)) =
          1 + ((N : ℝ) ^ D')⁻¹ * ∑ x : Fin D' → ZMod N,
            (Real.exp (B_T * shiftSingularSum w (evalLinFormVal c' x)) - 1) := by
        have hsum1 : ((N : ℝ) ^ D')⁻¹ * ∑ _x : Fin D' → ZMod N, (1 : ℝ) = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
            nsmul_eq_mul, mul_one, Nat.cast_pow, inv_mul_cancel₀ hND_pos.ne']
        rw [Finset.sum_sub_distrib, mul_sub, hsum1]; ring
      have hδ_half : δ_sing ≤ 1 / 2 := min_le_left _ _
      linarith
    have hCT_sing : C_T * (4 * δ_sing) ≤ ε / 4 := by
      have hδ2 : δ_sing ≤ ε / (16 * C_T) := min_le_right _ _
      calc C_T * (4 * δ_sing) ≤ C_T * (4 * (ε / (16 * C_T))) :=
            mul_le_mul_of_nonneg_left (by linarith) hCT_pos.le
        _ = ε / 4 := by field_simp [hCT_pos.ne']; ring
    calc ((N : ℝ) ^ D')⁻¹ * (∑ x ∈ Good, |J x - 1|)
        ≤ ((N : ℝ) ^ D')⁻¹ * ∑ x : Fin D' → ZMod N,
            (ε_corr * Real.exp (B_T * shiftSingularSum w (evalLinFormVal c' x)) +
              C_T * (Real.exp (B_T * shiftSingularSum w (evalLinFormVal c' x)) - 1)) :=
          mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hpt).trans hsub_univ) (by positivity)
      _ = ε_corr * (((N : ℝ) ^ D')⁻¹ * ∑ x : Fin D' → ZMod N,
            Real.exp (B_T * shiftSingularSum w (evalLinFormVal c' x))) +
          C_T * (((N : ℝ) ^ D')⁻¹ * ∑ x : Fin D' → ZMod N,
            (Real.exp (B_T * shiftSingularSum w (evalLinFormVal c' x)) - 1)) := by
          rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
      _ ≤ ε_corr * 3 + C_T * (4 * δ_sing) :=
          add_le_add (mul_le_mul_of_nonneg_left hexp_avg_le hε_corr.le)
            (mul_le_mul_of_nonneg_left hsing_le hCT_pos.le)
      _ ≤ ε / 4 + ε / 4 := by dsimp [ε_corr]; linarith
      _ = ε / 2 := by ring
  -- 2. Diagonal (`Diag`) bound: `≤ ε / 2`.
  have hdiag_bound : ((N : ℝ) ^ D')⁻¹ * (∑ x ∈ Diag, |J x - 1|) ≤ ε / 2 := by
    have hJ_bound : ∀ x : Fin D' → ZMod N,
        |J x - 1| ≤ (2 + (T₂ : ℝ) + 2 * (T₂ : ℝ) * C_mom) * Lr ^ (T₂ + 4 ^ T₂) := by
      intro x
      have hJ_nn : 0 ≤ J x := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        Finset.prod_nonneg fun _ _ ↦ gyMajorantInt_nonneg hm1 hW1 hR2 _)
      have hprod_pt : ∀ y₀ ∈ Finset.Ico lo (lo + H),
          (∏ i : Fin t', gyMajorantInt m W R
            ((W : ℤ) * ((y₀ : ℤ) + evalLinFormVal c' x i) + (b₀ : ℤ))) ≤
          1 + (t' : ℝ) + ∑ i : Fin t',
            (gyMajorantInt m W R
              ((W : ℤ) * ((y₀ : ℤ) + evalLinFormVal c' x i) + (b₀ : ℤ))) ^ T₂ :=
        fun y₀ _ ↦ prod_le_one_add_sum_pow ht' (fun _ ↦ gyMajorantInt_nonneg hm1 hW1 hR2 _)
      have hshift_mom : ∀ i : Fin t',
          (H : ℝ)⁻¹ * ∑ y₀ ∈ Finset.Ico lo (lo + H),
            (gyMajorantInt m W R
              ((W : ℤ) * ((y₀ : ℤ) + evalLinFormVal c' x i) + (b₀ : ℤ))) ^ T₂ ≤
          2 * C_mom * Lr ^ (T₂ + 4 ^ T₂) := by
        intro i
        let hi_nat : ℕ := ( ∑ a : Fin D', (c' i a : ZMod N) * x a ).val
        have hhi_lt : hi_nat < N := ZMod.val_lt _
        have harg_eq : ∀ y₀ : ℕ,
            (W : ℤ) * ((y₀ : ℤ) + evalLinFormVal c' x i) + (b₀ : ℤ) =
              (W : ℤ) * ((y₀ + hi_nat : ℕ) : ℤ) + (b₀ : ℤ) := fun y₀ ↦ by
          dsimp [evalLinFormVal, hi_nat]
        simp_rw [harg_eq]
        have himg_sub : (Finset.Ico lo (lo + H)).image (· + hi_nat) ⊆
            Finset.Ico lo (lo + 2 * H) := by
          intro y hy
          obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
          have hy₀' := Finset.mem_Ico.mp hy₀
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hsum_le_2H : ∑ y₀ ∈ Finset.Ico lo (lo + H),
            (gyMajorantInt m W R ((W : ℤ) * ((y₀ + hi_nat : ℕ) : ℤ) + (b₀ : ℤ))) ^ T₂ ≤
            ∑ y ∈ Finset.Ico lo (lo + 2 * H),
              (gyMajorantInt m W R ((W : ℤ) * (y : ℤ) + (b₀ : ℤ))) ^ T₂ := by
          rw [← Finset.sum_image (f := fun y : ℕ ↦
            (gyMajorantInt m W R ((W : ℤ) * (y : ℤ) + (b₀ : ℤ))) ^ T₂)
            (fun y₁ _ y₂ _ h ↦ Nat.add_right_cancel h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦
            pow_nonneg (gyMajorantInt_nonneg hm1 hW1 hR2 _) _
        have h2H_ge : R ^ (4 * T₂) ≤ 2 * H :=
          le_trans (Nat.pow_le_pow_right (by omega) (by omega : 4 * T₂ ≤ 4 * T₂ + 1))
            (le_trans hRH (by omega))
        have hmom_2H := hmom hm1 hW1 hR2 (by omega : 1 ≤ 2 * H) h2H_ge hbW lo
        calc (H : ℝ)⁻¹ * ∑ y₀ ∈ Finset.Ico lo (lo + H),
                (gyMajorantInt m W R ((W : ℤ) * ((y₀ + hi_nat : ℕ) : ℤ) + (b₀ : ℤ))) ^ T₂
            ≤ 2 * (((2 * H : ℕ) : ℝ)⁻¹ * ∑ y ∈ Finset.Ico lo (lo + 2 * H),
                (gyMajorantInt m W R ((W : ℤ) * (y : ℤ) + (b₀ : ℤ))) ^ T₂) := by
              have hrew : 2 * (((2 * H : ℕ) : ℝ)⁻¹ * ∑ y ∈ Finset.Ico lo (lo + 2 * H),
                  (gyMajorantInt m W R ((W : ℤ) * (y : ℤ) + (b₀ : ℤ))) ^ T₂) =
                  (H : ℝ)⁻¹ * ∑ y ∈ Finset.Ico lo (lo + 2 * H),
                    (gyMajorantInt m W R ((W : ℤ) * (y : ℤ) + (b₀ : ℤ))) ^ T₂ := by
                push_cast; field_simp [hH_pos.ne']
              rw [hrew]
              exact mul_le_mul_of_nonneg_left hsum_le_2H (by positivity)
          _ ≤ 2 * (C_mom * Lr ^ (T₂ + 4 ^ T₂)) :=
              mul_le_mul_of_nonneg_left hmom_2H (by norm_num)
          _ = 2 * C_mom * Lr ^ (T₂ + 4 ^ T₂) := by ring
      have hJ_le : J x ≤ 1 + (t' : ℝ) + (t' : ℝ) * (2 * C_mom * Lr ^ (T₂ + 4 ^ T₂)) := by
        calc J x ≤ (H : ℝ)⁻¹ * ∑ y₀ ∈ Finset.Ico lo (lo + H),
                (1 + (t' : ℝ) + ∑ i : Fin t',
                  (gyMajorantInt m W R
                    ((W : ℤ) * ((y₀ : ℤ) + evalLinFormVal c' x i) + (b₀ : ℤ))) ^ T₂) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hprod_pt) (by positivity)
          _ = 1 + (t' : ℝ) + ∑ i : Fin t',
                ((H : ℝ)⁻¹ * ∑ y₀ ∈ Finset.Ico lo (lo + H),
                  (gyMajorantInt m W R
                    ((W : ℤ) * ((y₀ : ℤ) + evalLinFormVal c' x i) + (b₀ : ℤ))) ^ T₂) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left,
                nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hH_pos.ne', one_mul,
                Finset.sum_comm, Finset.mul_sum]
          _ ≤ 1 + (t' : ℝ) + ∑ _i : Fin t', (2 * C_mom * Lr ^ (T₂ + 4 ^ T₂)) :=
              add_le_add_right (Finset.sum_le_sum fun i _ ↦ hshift_mom i) _
          _ = 1 + (t' : ℝ) + (t' : ℝ) * (2 * C_mom * Lr ^ (T₂ + 4 ^ T₂)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have habs_J : |J x - 1| ≤ J x + 1 :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg hJ_nn, abs_one])
      have hLr_pow1 : 1 ≤ Lr ^ (T₂ + 4 ^ T₂) := one_le_pow₀ hLr_ge1
      have ht'_le : (t' : ℝ) ≤ (T₂ : ℝ) := Nat.cast_le.mpr ht'
      calc |J x - 1| ≤ 2 + (t' : ℝ) + (t' : ℝ) * (2 * C_mom * Lr ^ (T₂ + 4 ^ T₂)) := by linarith
        _ ≤ (2 + (T₂ : ℝ)) * Lr ^ (T₂ + 4 ^ T₂) +
              (T₂ : ℝ) * (2 * C_mom * Lr ^ (T₂ + 4 ^ T₂)) := by
            have h1 : 2 + (t' : ℝ) ≤ (2 + (T₂ : ℝ)) * Lr ^ (T₂ + 4 ^ T₂) := by
              calc 2 + (t' : ℝ) ≤ (2 + (T₂ : ℝ)) * 1 := by linarith
                _ ≤ (2 + (T₂ : ℝ)) * Lr ^ (T₂ + 4 ^ T₂) :=
                    mul_le_mul_of_nonneg_left hLr_pow1 (by positivity)
            have h2 : (t' : ℝ) * (2 * C_mom * Lr ^ (T₂ + 4 ^ T₂)) ≤
                (T₂ : ℝ) * (2 * C_mom * Lr ^ (T₂ + 4 ^ T₂)) :=
              mul_le_mul_of_nonneg_right ht'_le (by positivity)
            linarith
        _ = (2 + (T₂ : ℝ) + 2 * (T₂ : ℝ) * C_mom) * Lr ^ (T₂ + 4 ^ T₂) := by ring
    have hdiag_frac := card_diag_le hpN hLN c' hc'L hlin'
    have ht'_sq : (t' : ℝ) ^ 2 ≤ (T₂ : ℝ) ^ 2 + 1 := by
      have : (t' : ℝ) ≤ (T₂ : ℝ) := Nat.cast_le.mpr ht'
      nlinarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hpN.pos
    have hratio : Lr ^ (T₂ + 4 ^ T₂) / (N : ℝ) ≤ Lr⁻¹ := by
      rw [div_le_iff₀ hN_pos]
      have hpow_eq : Lr ^ E_win = Lr ^ (T₂ + 4 ^ T₂) * Lr := by
        rw [hE_eq]; dsimp [T₂]; rw [pow_succ]
      calc Lr ^ (T₂ + 4 ^ T₂) = Lr⁻¹ * Lr ^ E_win := by
            rw [hpow_eq]; field_simp [hLr_pos.ne']
        _ ≤ Lr⁻¹ * (N : ℝ) := mul_le_mul_of_nonneg_left hNR (by positivity)
    calc ((N : ℝ) ^ D')⁻¹ * (∑ x ∈ Diag, |J x - 1|)
        ≤ ((N : ℝ) ^ D')⁻¹ * ∑ _x ∈ Diag,
            ((2 + (T₂ : ℝ) + 2 * (T₂ : ℝ) * C_mom) * Lr ^ (T₂ + 4 ^ T₂)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hJ_bound x) (by positivity)
      _ = ((Diag.card : ℝ) / ((N : ℝ) ^ D')) *
            ((2 + (T₂ : ℝ) + 2 * (T₂ : ℝ) * C_mom) * Lr ^ (T₂ + 4 ^ T₂)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_eq_div]
      _ ≤ (((T₂ : ℝ) ^ 2 + 1) / (N : ℝ)) *
            ((2 + (T₂ : ℝ) + 2 * (T₂ : ℝ) * C_mom) * Lr ^ (T₂ + 4 ^ T₂)) := by
          refine mul_le_mul_of_nonneg_right
            (hdiag_frac.trans (div_le_div_of_nonneg_right ht'_sq hN_pos.le)) (by positivity)
      _ = C_diag * (Lr ^ (T₂ + 4 ^ T₂) / (N : ℝ)) := by rw [hCdiag_eq]; ring
      _ ≤ C_diag * Lr⁻¹ := mul_le_mul_of_nonneg_left hratio hCdiag_pos.le
      _ ≤ ε / 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ hLr_pos]
          have h1 := (div_le_iff₀ hε).mp hLr_diag
          linarith only [h1, hCdiag_pos]
  exact hpart.trans ((add_le_add hgood_bound hdiag_bound).trans_eq (by ring))

/-! ### Section 3: Block-Diagonal System Doubling and Short-Window Variance -/

private def doubleForm {D t : ℕ} (c : Fin t → Fin D → ℤ)
    (i : Fin (2 * t)) (a : Fin (2 * D)) : ℤ :=
  if hi : i.val < t then
    if ha : a.val < D then c ⟨i.val, hi⟩ ⟨a.val, ha⟩ else 0
  else
    if ha : a.val < D then 0 else c ⟨i.val - t, by omega⟩ ⟨a.val - D, by omega⟩

private lemma doubleForm_admissible {D t L : ℕ} {c : Fin t → Fin D → ℤ}
    (hnz : ∀ i, ∃ a, c i a ≠ 0) (hcL : ∀ i a, |c i a| ≤ L)
    (hlin : ∀ i j, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a) :
    (∀ i, ∃ a, doubleForm c i a ≠ 0) ∧
    (∀ i a, |doubleForm c i a| ≤ L) ∧
    (∀ i j, i ≠ j → ∃ a b,
      doubleForm c i a * doubleForm c j b ≠ doubleForm c i b * doubleForm c j a) := by
  refine ⟨fun i ↦ ?_, fun i a ↦ ?_, fun i j hij ↦ ?_⟩
  · by_cases hi : i.val < t
    · obtain ⟨a₀, ha₀⟩ := hnz ⟨i.val, hi⟩
      exact ⟨⟨a₀.val, by omega⟩, by simp [doubleForm, hi, a₀.isLt, ha₀]⟩
    · obtain ⟨a₀, ha₀⟩ := hnz ⟨i.val - t, by omega⟩
      refine ⟨⟨D + a₀.val, by omega⟩, ?_⟩
      have hnot : ¬ (D + a₀.val < D) := by omega
      have hsub : D + a₀.val - D = a₀.val := by omega
      simp [doubleForm, hi, hnot, hsub, ha₀]
  · dsimp only [doubleForm]
    split_ifs <;> [exact hcL _ _; simp; simp; exact hcL _ _]
  · by_cases hi : i.val < t
    · by_cases hj : j.val < t
      · have hij' : (⟨i.val, hi⟩ : Fin t) ≠ ⟨j.val, hj⟩ :=
          fun h ↦ hij (Fin.ext (Fin.mk.inj h))
        obtain ⟨a, b, hab⟩ := hlin _ _ hij'
        exact ⟨⟨a.val, by omega⟩, ⟨b.val, by omega⟩,
          by simpa [doubleForm, hi, hj, a.isLt, b.isLt] using hab⟩
      · obtain ⟨a₀, ha₀⟩ := hnz ⟨i.val, hi⟩
        obtain ⟨b₀, hb₀⟩ := hnz ⟨j.val - t, by omega⟩
        refine ⟨⟨a₀.val, by omega⟩, ⟨D + b₀.val, by omega⟩, ?_⟩
        have hnot : ¬ (D + b₀.val < D) := by omega
        have hsub : D + b₀.val - D = b₀.val := by omega
        simp [doubleForm, hi, hj, a₀.isLt, hnot, hsub, mul_ne_zero ha₀ hb₀]
    · by_cases hj : j.val < t
      · obtain ⟨a₀, ha₀⟩ := hnz ⟨i.val - t, by omega⟩
        obtain ⟨b₀, hb₀⟩ := hnz ⟨j.val, hj⟩
        refine ⟨⟨D + a₀.val, by omega⟩, ⟨b₀.val, by omega⟩, ?_⟩
        have hnot : ¬ (D + a₀.val < D) := by omega
        have hsub : D + a₀.val - D = a₀.val := by omega
        simp [doubleForm, hi, hj, b₀.isLt, hnot, hsub, mul_ne_zero ha₀ hb₀]
      · have hij' : (⟨i.val - t, by omega⟩ : Fin t) ≠ ⟨j.val - t, by omega⟩ := by
          intro h; have hv := Fin.mk.inj h; exact hij (Fin.ext (by omega))
        obtain ⟨a, b, hab⟩ := hlin _ _ hij'
        refine ⟨⟨D + a.val, by omega⟩, ⟨D + b.val, by omega⟩, ?_⟩
        have hna : ¬ (D + a.val < D) := by omega
        have hnb : ¬ (D + b.val < D) := by omega
        have hsa : D + a.val - D = a.val := by omega
        have hsb : D + b.val - D = b.val := by omega
        simpa [doubleForm, hi, hj, hna, hnb, hsa, hsb] using hab

private lemma doubleForm_avg_eq_sq {D t N : ℕ} [NeZero N] (c : Fin t → Fin D → ℤ)
    (ν : ZMod N → ℝ) :
    (∑ z : Fin (2 * D) → ZMod N,
        ∏ i : Fin (2 * t), ν (∑ a : Fin (2 * D), (doubleForm c i a : ZMod N) * z a)) /
      ((N : ℝ) ^ (2 * D)) =
    ((∑ x : Fin D → ZMod N,
        ∏ i : Fin t, ν (∑ a : Fin D, (c i a : ZMod N) * x a)) / ((N : ℝ) ^ D)) ^ 2 := by
  let eD : (Fin (2 * D) → ZMod N) ≃ (Fin D → ZMod N) × (Fin D → ZMod N) :=
    { toFun := fun z ↦ (fun a ↦ z ⟨a.val, by omega⟩, fun a ↦ z ⟨D + a.val, by omega⟩)
      invFun := fun xy a ↦
        if ha : a.val < D then xy.1 ⟨a.val, ha⟩ else xy.2 ⟨a.val - D, by omega⟩
      left_inv := fun z ↦ by
        ext a; by_cases ha : a.val < D
        · simp [ha]
        · have heq : D + (a.val - D) = a.val := by omega
          simp [ha, heq]
      right_inv := fun xy ↦ by
        refine Prod.ext (funext fun a ↦ by simp [a.isLt]) (funext fun a ↦ ?_)
        have hnot : ¬ (D + a.val < D) := by omega
        have hsub : D + a.val - D = a.val := by omega
        simp [hnot, hsub] }
  let et : Fin t ⊕ Fin t ≃ Fin (2 * t) :=
    { toFun := fun s ↦ match s with
        | Sum.inl i => ⟨i.val, by omega⟩
        | Sum.inr i => ⟨t + i.val, by omega⟩
      invFun := fun i ↦
        if hi : i.val < t then Sum.inl ⟨i.val, hi⟩ else Sum.inr ⟨i.val - t, by omega⟩
      left_inv := fun s ↦ by
        cases s with
        | inl i => simp [i.isLt]
        | inr i =>
          have hnot : ¬ (t + i.val < t) := by omega
          have hsub : t + i.val - t = i.val := by omega
          simp [hnot, hsub]
      right_inv := fun i ↦ by
        by_cases hi : i.val < t
        · simp [hi]
        · have heq : t + (i.val - t) = i.val := by omega
          simp [hi, heq] }
  let esD : Fin D ⊕ Fin D ≃ Fin (2 * D) :=
    { toFun := fun s ↦ match s with
        | Sum.inl a => ⟨a.val, by omega⟩
        | Sum.inr a => ⟨D + a.val, by omega⟩
      invFun := fun a ↦
        if ha : a.val < D then Sum.inl ⟨a.val, ha⟩ else Sum.inr ⟨a.val - D, by omega⟩
      left_inv := fun s ↦ by
        cases s with
        | inl a => simp [a.isLt]
        | inr a =>
          have hnot : ¬ (D + a.val < D) := by omega
          have hsub : D + a.val - D = a.val := by omega
          simp [hnot, hsub]
      right_inv := fun a ↦ by
        by_cases ha : a.val < D
        · simp [ha]
        · have heq : D + (a.val - D) = a.val := by omega
          simp [ha, heq] }
  have hprod_split : ∀ (x y : Fin D → ZMod N),
      (∏ i : Fin (2 * t),
        ν (∑ a : Fin (2 * D), (doubleForm c i a : ZMod N) * eD.symm (x, y) a)) =
      (∏ i : Fin t, ν (∑ a : Fin D, (c i a : ZMod N) * x a)) *
      (∏ i : Fin t, ν (∑ a : Fin D, (c i a : ZMod N) * y a)) := by
    intro x y
    rw [← Equiv.prod_comp et, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 1
      rw [← Equiv.sum_comp esD, Fintype.sum_sum_type]
      have h1 : (∑ a : Fin D, (doubleForm c (et (Sum.inl i)) (esD (Sum.inl a)) : ZMod N) *
          eD.symm (x, y) (esD (Sum.inl a))) =
          ∑ a : Fin D, (c i a : ZMod N) * x a :=
        Finset.sum_congr rfl fun a _ ↦ by simp [et, esD, doubleForm, i.isLt, a.isLt, eD]
      have h2 : (∑ a : Fin D, (doubleForm c (et (Sum.inl i)) (esD (Sum.inr a)) : ZMod N) *
          eD.symm (x, y) (esD (Sum.inr a))) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by
          have hna : ¬ (D + a.val < D) := by omega
          simp [et, esD, doubleForm, i.isLt, hna]
      rw [h1, h2, add_zero]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 1
      rw [← Equiv.sum_comp esD, Fintype.sum_sum_type]
      have hni : ¬ (t + i.val < t) := by omega
      have hsi : t + i.val - t = i.val := by omega
      have h1 : (∑ a : Fin D, (doubleForm c (et (Sum.inr i)) (esD (Sum.inl a)) : ZMod N) *
          eD.symm (x, y) (esD (Sum.inl a))) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by simp [et, esD, doubleForm, hni, a.isLt]
      have h2 : (∑ a : Fin D, (doubleForm c (et (Sum.inr i)) (esD (Sum.inr a)) : ZMod N) *
          eD.symm (x, y) (esD (Sum.inr a))) =
          ∑ a : Fin D, (c i a : ZMod N) * y a :=
        Finset.sum_congr rfl fun a _ ↦ by
          have hna : ¬ (D + a.val < D) := by omega
          have hsa : D + a.val - D = a.val := by omega
          simp [et, esD, doubleForm, hni, hna, hsi, hsa, eD]
      rw [h1, h2, zero_add]
  have hsum_eq : (∑ z : Fin (2 * D) → ZMod N,
      ∏ i : Fin (2 * t), ν (∑ a : Fin (2 * D), (doubleForm c i a : ZMod N) * z a)) =
      (∑ x : Fin D → ZMod N, ∏ i : Fin t, ν (∑ a : Fin D, (c i a : ZMod N) * x a)) ^ 2 := by
    rw [← Equiv.sum_comp eD.symm
      (fun z ↦ ∏ i : Fin (2 * t), ν (∑ a : Fin (2 * D), (doubleForm c i a : ZMod N) * z a)),
      Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hprod_split x y]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [hsum_eq, show 2 * D = D + D from two_mul D, pow_add, ← sq, div_pow]

/-- Second-moment short-window variance theorem: for every complexity $(T, L)$ and
$\varepsilon > 0$, choosing $w \ge w_0$, $W$ divisible by all primes $\le w$, $R \ge R_0$, and
prime window length $N$ with $(\log R)^{2 T + 4^{2 T} + 1} \le N \le H$ and $H \ge R^{8 T + 1}$,
the empirical variance over $y_0 \in [\mathrm{lo}, \mathrm{lo} + H)$ of every admissible
linear-form correlation of size $t \le T$ is at most $\varepsilon$. -/
theorem shortWindow_linearForms_variance_le (T L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let m : ℕ := 16 * (2 * T) + 4
    let E_win : ℕ := 2 * T + 4 ^ (2 * T) + 1
    ∃ w₀ : ℕ, ∀ w ≥ w₀, ∀ {W : ℕ}, 1 ≤ W → (∀ p, p.Prime → p ≤ w → p ∣ W) →
      ∃ R₀ : ℕ, ∀ {R N b₀ H : ℕ} [NeZero N], R₀ ≤ R → N.Prime → 2 * L ^ 2 < N →
        (Real.log (R : ℝ)) ^ E_win ≤ (N : ℝ) → N ≤ H → R ^ (4 * (2 * T) + 1) ≤ H →
        1 ≤ b₀ → Nat.Coprime b₀ W →
        ∀ (lo D t : ℕ), t ≤ T → ∀ (c : Fin t → Fin D → ℤ),
          (∀ i, ∃ a, c i a ≠ 0) →
          (∀ i a, |c i a| ≤ L) →
          (∀ i j, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a) →
          (H : ℝ)⁻¹ *
            (∑ y₀ ∈ Finset.Ico lo (lo + H),
              ((∑ x : Fin D → ZMod N,
                ∏ i : Fin t, gyMajorant m W N R (W * y₀ + b₀)
                  (∑ a : Fin D, (c i a : ZMod N) * x a)) / ((N : ℝ) ^ D) - 1) ^ 2) ≤ ε := by
  intro m_let E_let
  obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, m = 16 * (2 * T) + 4 := ⟨_, rfl⟩
  obtain ⟨E_win, hE_eq⟩ : ∃ E_win : ℕ, E_win = 2 * T + 4 ^ (2 * T) + 1 := ⟨_, rfl⟩
  dsimp only [m_let, E_let]
  rw [← hm_eq, ← hE_eq]
  obtain ⟨w₀, hw₀⟩ := abs_shortWindow_linearForms_avg_sub_one_le T L (ε := ε / 4) (by positivity)
  rw [← hm_eq, ← hE_eq] at hw₀
  refine ⟨w₀, fun w hw {W} hW1 hW_dvd ↦ ?_⟩
  obtain ⟨R₀, hR₀⟩ := hw₀ w hw hW1 hW_dvd
  refine ⟨max 2 R₀, fun {R N b₀ H} _ hR hpN hLN hNR hNH hRH hb₀1 hbW lo D t ht c hnz hcL hlin ↦ ?_⟩
  have hR2 : 2 ≤ R := (le_max_left 2 R₀).trans hR
  have hR_ge : R₀ ≤ R := (le_max_right 2 R₀).trans hR
  have hH1 : 1 ≤ H := le_trans (Nat.one_le_pow _ _ (by omega)) hRH
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH1
  let I : ℕ → ℝ := fun y₀ ↦
    (∑ x : Fin D → ZMod N,
      ∏ i : Fin t, gyMajorant m W N R (W * y₀ + b₀)
        (∑ a : Fin D, (c i a : ZMod N) * x a)) / ((N : ℝ) ^ D)
  have hM1 := hR₀ hR_ge hpN hLN hNR hNH hRH hb₀1 hbW lo D t (by omega) c hnz hcL hlin
  obtain ⟨hd_nz, hd_L, hd_lin⟩ := doubleForm_admissible hnz hcL hlin
  have hM2_raw := hR₀ hR_ge hpN hLN hNR hNH hRH hb₀1 hbW lo (2 * D) (2 * t) (by omega)
    (doubleForm c) hd_nz hd_L hd_lin
  have hM2_eq : ∀ y₀ : ℕ,
      (∑ z : Fin (2 * D) → ZMod N,
        ∏ i : Fin (2 * t), gyMajorant m W N R (W * y₀ + b₀)
          (∑ a : Fin (2 * D), (doubleForm c i a : ZMod N) * z a)) / ((N : ℝ) ^ (2 * D)) =
      (I y₀) ^ 2 :=
    fun y₀ ↦ doubleForm_avg_eq_sq c (gyMajorant m W N R (W * y₀ + b₀))
  simp_rw [hM2_eq] at hM2_raw
  have hexpand : (H : ℝ)⁻¹ * ∑ y₀ ∈ Finset.Ico lo (lo + H), (I y₀ - 1) ^ 2 =
      ((H : ℝ)⁻¹ * ∑ y₀ ∈ Finset.Ico lo (lo + H), (I y₀) ^ 2 - 1) -
        2 * ((H : ℝ)⁻¹ * ∑ y₀ ∈ Finset.Ico lo (lo + H), I y₀ - 1) := by
    have hpt : ∀ y₀, (I y₀ - 1) ^ 2 = (I y₀) ^ 2 - 2 * I y₀ + 1 := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one]
    field_simp [hH_pos.ne']
    ring
  have h1 := (abs_sub_le_iff.mp hM1).2
  have h2 := (abs_sub_le_iff.mp hM2_raw).1
  change (H : ℝ)⁻¹ * ∑ y₀ ∈ Finset.Ico lo (lo + H), (I y₀ - 1) ^ 2 ≤ ε
  rw [hexpand]
  linarith

/-! ### Section 4: Good Short-Window Extraction via Markov and Cauchy–Schwarz -/

private lemma sq_sum_mul_le_swm {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    (∑ i ∈ s, u i * v i) ^ 2 ≤ (∑ i ∈ s, (u i) ^ 2) * (∑ i ∈ s, (v i) ^ 2) := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (u i * v j - u j * v i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (∑ i ∈ s, ∑ j ∈ s, (u i * v j - u j * v i) ^ 2) =
      2 * ((∑ i ∈ s, (u i) ^ 2) * (∑ j ∈ s, (v j) ^ 2) - (∑ i ∈ s, u i * v i) ^ 2) := by
    have hpt : ∀ i j, (u i * v j - u j * v i) ^ 2 =
        (u i) ^ 2 * (v j) ^ 2 + (u j) ^ 2 * (v i) ^ 2 - 2 * ((u i * v i) * (u j * v j)) :=
      fun _ _ ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.mul_sum, sq]
    ring
  linarith

/-- Extraction of a good short window: for every $(D, T, L)$ with $1 \le T$ and $1 \le L$, every
transference tolerance $\eta > 0$, and every density parameter $\delta > 0$, choosing $w \ge w_0$,
$W$ divisible by all primes $\le w$, $R \ge R_0$, and prime $N$ with $2 L^2 < N$,
$(\log R)^{2 T + 4^{2 T} + 1} \le N \le H$, and $H \ge R^{8 T + 1}$, any majorized family
$0 \le f_{y_0} \le \nu_{y_0}$ whose window-averaged `zmodAvgGF` is at least $2 \delta$ admits a
window origin $y_0 \in [\mathrm{lo}, \mathrm{lo} + H)$ satisfying both
`HasGenLinearFormsCond D T L η ν_{y₀}` and `δ ≤ zmodAvgGF (f y₀)`. -/
theorem exists_good_shortWindow_gyMajorant (D T L : ℕ) (hT : 1 ≤ T) (hL : 1 ≤ L)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    let m : ℕ := 16 * (2 * T) + 4
    let E_win : ℕ := 2 * T + 4 ^ (2 * T) + 1
    ∃ w₀ : ℕ, ∀ w ≥ w₀, ∀ {W : ℕ}, 1 ≤ W → (∀ p, p.Prime → p ≤ w → p ∣ W) →
      ∃ R₀ : ℕ, ∀ {R N b₀ H : ℕ} [NeZero N], N.Prime →
        R₀ ≤ R → 2 * L ^ 2 < N →
        (Real.log (R : ℝ)) ^ E_win ≤ (N : ℝ) → N ≤ H → R ^ (4 * (2 * T) + 1) ≤ H →
        1 ≤ b₀ → Nat.Coprime b₀ W →
        ∀ (lo : ℕ) (f : ℕ → ZMod N → ℝ),
          (∀ y₀ ∈ Finset.Ico lo (lo + H), ∀ x : ZMod N,
            0 ≤ f y₀ x ∧ f y₀ x ≤ gyMajorant m W N R (W * y₀ + b₀) x) →
          2 * δ ≤ (H : ℝ)⁻¹ * (∑ y₀ ∈ Finset.Ico lo (lo + H), zmodAvgGF (f y₀)) →
          ∃ y₀ ∈ Finset.Ico lo (lo + H),
            HasGenLinearFormsCond D T L η (gyMajorant m W N R (W * y₀ + b₀)) ∧
            δ ≤ zmodAvgGF (f y₀) := by
  classical
  intro m_let E_let
  obtain ⟨m, E_win, hm_eq, hE_eq⟩ :
    ∃ m E_win : ℕ, m = 16 * (2 * T) + 4 ∧ E_win = 2 * T + 4 ^ (2 * T) + 1 := ⟨_, _, rfl, rfl⟩
  dsimp only [m_let, E_let]
  rw [← hm_eq, ← hE_eq]
  obtain ⟨M_adm, hMadm_eq⟩ : ∃ M_adm : ℕ, M_adm = (T + 1) * (2 * L + 1) ^ (D * T) := ⟨_, rfl⟩
  have hMadm_pos : (0 : ℝ) < (M_adm : ℝ) := by rw [hMadm_eq]; positivity
  obtain ⟨δ₀, hδ₀_eq⟩ : ∃ δ₀ : ℝ, δ₀ = min δ 1 := ⟨_, rfl⟩
  have hδ₀_pos : 0 < δ₀ := by rw [hδ₀_eq]; exact lt_min hδ zero_lt_one
  have hδ₀_le_δ : δ₀ ≤ δ := by rw [hδ₀_eq]; exact min_le_left _ _
  obtain ⟨ε_var, hε_eq⟩ : ∃ ε_var : ℝ, ε_var = min 1 (η ^ 2 * δ₀ ^ 2 / (8 * (M_adm : ℝ))) :=
    ⟨_, rfl⟩
  have hε_var_pos : 0 < ε_var := by rw [hε_eq]; exact lt_min zero_lt_one (by positivity)
  have hε_le1 : ε_var ≤ 1 := by rw [hε_eq]; exact min_le_left _ _
  have hε_le2 : ε_var ≤ η ^ 2 * δ₀ ^ 2 / (8 * (M_adm : ℝ)) := by
    rw [hε_eq]; exact min_le_right _ _
  obtain ⟨w₀, hw₀⟩ := shortWindow_linearForms_variance_le T L hε_var_pos
  rw [← hm_eq, ← hE_eq] at hw₀
  refine ⟨w₀, fun w hw {W} hW1 hW_dvd ↦ ?_⟩
  obtain ⟨R₀, hR₀⟩ := hw₀ w hw hW1 hW_dvd
  refine ⟨max 2 R₀, fun {R N b₀ H} _ hpN hR hLN hNR hNH hRH hb₀1 hbW lo f hf_maj hf_avg ↦ ?_⟩
  have hR2 : 2 ≤ R := (le_max_left 2 R₀).trans hR
  have hR_ge : R₀ ≤ R := (le_max_right 2 R₀).trans hR
  have hm1 : 1 ≤ m := by omega
  have hH1 : 1 ≤ H := le_trans (Nat.one_le_pow _ _ (by omega)) hRH
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hpN.pos
  set Win : Finset ℕ := Finset.Ico lo (lo + H)
  have hWin_card : Win.card = H := by simp [Win]
  let Good : Finset ℕ := Win.filter fun y₀ ↦
    HasGenLinearFormsCond D T L η (gyMajorant m W N R (W * y₀ + b₀))
  let Bad : Finset ℕ := Win.filter fun y₀ ↦
    ¬ HasGenLinearFormsCond D T L η (gyMajorant m W N R (W * y₀ + b₀))
  -- 1. Bound `Bad.card / H ≤ δ₀ ^ 2 / 8` by union bound and Markov's inequality.
  have hBad_frac : (Bad.card : ℝ) / (H : ℝ) ≤ δ₀ ^ 2 / 8 := by
    obtain ⟨BddMat, hBdd_eq⟩ : ∃ BddMat : ∀ t : ℕ, Finset (Fin t → Fin D → ℤ),
      BddMat = fun t ↦ Fintype.piFinset fun _ : Fin t ↦ Fintype.piFinset fun _ : Fin D ↦
        Finset.Icc (-(L : ℤ)) (L : ℤ) := ⟨_, rfl⟩
    obtain ⟨AdmMat, hAdm_eq⟩ : ∃ AdmMat : ∀ t : ℕ, Finset (Fin t → Fin D → ℤ),
      AdmMat = fun t ↦ (BddMat t).filter fun c ↦
        (∀ i, ∃ a, c i a ≠ 0) ∧
        (∀ i j, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a) := ⟨_, rfl⟩
    obtain ⟨I_val, hIval_eq⟩ : ∃ I_val : ∀ t : ℕ, (Fin t → Fin D → ℤ) → ℕ → ℝ,
      I_val = fun t c y₀ ↦
        (∑ x : Fin D → ZMod N,
          ∏ i : Fin t, gyMajorant m W N R (W * y₀ + b₀)
            (∑ a : Fin D, (c i a : ZMod N) * x a)) / ((N : ℝ) ^ D) := ⟨_, rfl⟩
    have hpt_bad : ∀ y₀ ∈ Win,
        (if y₀ ∈ Bad then η ^ 2 else 0) ≤
          ∑ t ∈ Finset.Icc 1 T, ∑ c ∈ AdmMat t, (I_val t c y₀ - 1) ^ 2 := by
      intro y₀ hy₀
      split_ifs with hbad
      · have hex_viol : ∃ t ≤ T, ∃ c : Fin t → Fin D → ℤ,
            (∀ i, ∃ a, c i a ≠ 0) ∧ (∀ i a, |c i a| ≤ L) ∧
            (∀ i j, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a) ∧
            η < |I_val t c y₀ - 1| := by
          by_contra hall
          push Not at hall
          exact (Finset.mem_filter.mp hbad).2 fun t htT c hnz hcL hlin ↦ by
            have hle := hall t htT c hnz hcL hlin
            rwa [hIval_eq] at hle
        obtain ⟨t, htT, c, hnz, hcL, hlin, hgt_I⟩ := hex_viol
        have ht_pos : 1 ≤ t := by
          by_contra ht0
          have ht_eq : t = 0 := by omega
          subst ht_eq
          have hND_ne : ((N : ℝ) ^ D) ≠ 0 := pow_ne_zero D hN_pos.ne'
          rw [hIval_eq] at hgt_I
          simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const, Finset.card_univ,
            Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
            div_self hND_ne, sub_self, abs_zero] at hgt_I
          linarith only [hgt_I, hη]
        have hc_mem : c ∈ AdmMat t := by
          rw [hAdm_eq, hBdd_eq]
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
            Fintype.mem_piFinset.mpr fun a ↦ Finset.mem_Icc.mpr (abs_le.mp (hcL i a)), hnz, hlin⟩
        have hsq_lt : η ^ 2 ≤ (I_val t c y₀ - 1) ^ 2 := by
          calc η ^ 2 ≤ |I_val t c y₀ - 1| ^ 2 := pow_le_pow_left₀ hη.le hgt_I.le 2
            _ = (I_val t c y₀ - 1) ^ 2 := sq_abs _
        have h1 : (I_val t c y₀ - 1) ^ 2 ≤ ∑ c' ∈ AdmMat t, (I_val t c' y₀ - 1) ^ 2 :=
          Finset.single_le_sum (f := fun c' ↦ (I_val t c' y₀ - 1) ^ 2)
            (fun _ _ ↦ sq_nonneg _) hc_mem
        have h2 : (∑ c' ∈ AdmMat t, (I_val t c' y₀ - 1) ^ 2) ≤
            ∑ t' ∈ Finset.Icc 1 T, ∑ c' ∈ AdmMat t', (I_val t' c' y₀ - 1) ^ 2 :=
          Finset.single_le_sum (f := fun t' ↦ ∑ c' ∈ AdmMat t', (I_val t' c' y₀ - 1) ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.mem_Icc.mpr ⟨ht_pos, htT⟩)
        exact hsq_lt.trans (h1.trans h2)
      · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hlhs_sum : (H : ℝ)⁻¹ * ∑ y₀ ∈ Win, (if y₀ ∈ Bad then η ^ 2 else 0) =
        η ^ 2 * ((Bad.card : ℝ) / (H : ℝ)) := by
      have hfilt_eq : Win.filter (· ∈ Bad) = Bad := by
        ext y₀; simp only [Finset.mem_filter]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(Finset.mem_filter.mp h).1, h⟩⟩
      rw [← Finset.sum_filter, hfilt_eq, Finset.sum_const, nsmul_eq_mul]
      ring
    have hadm_card : ∀ t ∈ Finset.Icc 1 T, (AdmMat t).card ≤ (2 * L + 1) ^ (D * T) := by
      intro t htI
      have htT : t ≤ T := (Finset.mem_Icc.mp htI).2
      have hcard_Icc : (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by
        simp [Int.card_Icc]; omega
      calc (AdmMat t).card ≤ (BddMat t).card := by rw [hAdm_eq]; exact Finset.card_filter_le _ _
        _ = ((2 * L + 1) ^ D) ^ t := by rw [hBdd_eq]; simp [Fintype.card_piFinset, hcard_Icc]
        _ = (2 * L + 1) ^ (D * t) := (pow_mul _ D t).symm
        _ ≤ (2 * L + 1) ^ (D * T) :=
            Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left D htT)
    have hrhs_sum : (H : ℝ)⁻¹ *
        (∑ y₀ ∈ Win, ∑ t ∈ Finset.Icc 1 T, ∑ c ∈ AdmMat t, (I_val t c y₀ - 1) ^ 2) ≤
        (M_adm : ℝ) * ε_var := by
      have hcomm : (H : ℝ)⁻¹ *
          (∑ y₀ ∈ Win, ∑ t ∈ Finset.Icc 1 T, ∑ c ∈ AdmMat t, (I_val t c y₀ - 1) ^ 2) =
          ∑ t ∈ Finset.Icc 1 T, ∑ c ∈ AdmMat t,
            ((H : ℝ)⁻¹ * ∑ y₀ ∈ Win, (I_val t c y₀ - 1) ^ 2) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.sum_comm, Finset.mul_sum]
      rw [hcomm]
      have hterm_var : ∀ t ∈ Finset.Icc 1 T, ∀ c ∈ AdmMat t,
          (H : ℝ)⁻¹ * ∑ y₀ ∈ Win, (I_val t c y₀ - 1) ^ 2 ≤ ε_var := by
        intro t htI c hc
        rw [hAdm_eq, hBdd_eq] at hc
        obtain ⟨hcB, hnz, hlin⟩ := Finset.mem_filter.mp hc
        have hcL : ∀ i a, |c i a| ≤ (L : ℤ) := fun i a ↦
          abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hcB i) a))
        rw [hIval_eq]
        exact hR₀ hR_ge hpN hLN hNR hNH hRH hb₀1 hbW lo D t (Finset.mem_Icc.mp htI).2 c
          hnz hcL hlin
      calc ∑ t ∈ Finset.Icc 1 T, ∑ c ∈ AdmMat t,
              ((H : ℝ)⁻¹ * ∑ y₀ ∈ Win, (I_val t c y₀ - 1) ^ 2)
          ≤ ∑ t ∈ Finset.Icc 1 T, ∑ _c ∈ AdmMat t, ε_var :=
            Finset.sum_le_sum fun t htI ↦ Finset.sum_le_sum fun c hc ↦ hterm_var t htI c hc
        _ ≤ ∑ _t ∈ Finset.Icc 1 T, (((2 * L + 1) ^ (D * T) : ℕ) : ℝ) * ε_var := by
            refine Finset.sum_le_sum fun t htI ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hadm_card t htI) hε_var_pos.le
        _ ≤ (M_adm : ℝ) * ε_var := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, ← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ hε_var_pos.le
            rw [hMadm_eq]
            have hcard_t : T + 1 - 1 ≤ T + 1 := by omega
            exact_mod_cast Nat.mul_le_mul_right ((2 * L + 1) ^ (D * T)) hcard_t
    have hmarkov : η ^ 2 * ((Bad.card : ℝ) / (H : ℝ)) ≤ η ^ 2 * (δ₀ ^ 2 / 8) := by
      calc η ^ 2 * ((Bad.card : ℝ) / (H : ℝ))
          = (H : ℝ)⁻¹ * ∑ y₀ ∈ Win, (if y₀ ∈ Bad then η ^ 2 else 0) := hlhs_sum.symm
        _ ≤ (M_adm : ℝ) * ε_var :=
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_bad) (by positivity)).trans hrhs_sum
        _ ≤ (M_adm : ℝ) * (η ^ 2 * δ₀ ^ 2 / (8 * (M_adm : ℝ))) :=
            mul_le_mul_of_nonneg_left hε_le2 hMadm_pos.le
        _ = η ^ 2 * (δ₀ ^ 2 / 8) := by field_simp [hMadm_pos.ne']
    exact le_of_mul_le_mul_left hmarkov (sq_pos_of_pos hη)
  -- 2. Second moment of `zmodAvgGF ν_{y₀}` via the `t = 1, D = 1` variance bound.
  have hν_sq_avg : (H : ℝ)⁻¹ *
      (∑ y₀ ∈ Win, (zmodAvgGF (gyMajorant m W N R (W * y₀ + b₀))) ^ 2) ≤ 4 := by
    let c1 : Fin 1 → Fin 1 → ℤ := fun _ _ ↦ 1
    have hvar1 := hR₀ hR_ge hpN hLN hNR hNH hRH hb₀1 hbW lo 1 1 hT c1
      (fun _ ↦ ⟨0, one_ne_zero⟩)
      (fun _ _ ↦ by dsimp only [c1]; rw [abs_one]; exact_mod_cast hL)
      (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
    have hI1_eq : ∀ y₀ : ℕ,
        (∑ x : Fin 1 → ZMod N,
          ∏ i : Fin 1, gyMajorant m W N R (W * y₀ + b₀)
            (∑ a : Fin 1, (c1 i a : ZMod N) * x a)) / ((N : ℝ) ^ 1) =
        zmodAvgGF (gyMajorant m W N R (W * y₀ + b₀)) := by
      intro y₀
      rw [zmodAvgGF_def, pow_one]
      congr 1
      have h1 : ∀ x : Fin 1 → ZMod N,
          (∏ i : Fin 1, gyMajorant m W N R (W * y₀ + b₀)
            (∑ a : Fin 1, (c1 i a : ZMod N) * x a)) =
          gyMajorant m W N R (W * y₀ + b₀) (x 0) := fun x ↦ by
        simp [c1]
      simp_rw [h1]
      exact Equiv.sum_comp (Equiv.funUnique (Fin 1) (ZMod N))
        (gyMajorant m W N R (W * y₀ + b₀))
    simp_rw [hI1_eq] at hvar1
    have hpt_sq : ∀ y₀ ∈ Win,
        (zmodAvgGF (gyMajorant m W N R (W * y₀ + b₀))) ^ 2 ≤
          2 * (zmodAvgGF (gyMajorant m W N R (W * y₀ + b₀)) - 1) ^ 2 + 2 := fun y₀ _ ↦ by
      have hsq := sq_nonneg (zmodAvgGF (gyMajorant m W N R (W * y₀ + b₀)) - 2)
      nlinarith only [hsq]
    calc (H : ℝ)⁻¹ * ∑ y₀ ∈ Win, (zmodAvgGF (gyMajorant m W N R (W * y₀ + b₀))) ^ 2
        ≤ (H : ℝ)⁻¹ * ∑ y₀ ∈ Win,
            (2 * (zmodAvgGF (gyMajorant m W N R (W * y₀ + b₀)) - 1) ^ 2 + 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_sq) (by positivity)
      _ = 2 * ((H : ℝ)⁻¹ * ∑ y₀ ∈ Win,
            (zmodAvgGF (gyMajorant m W N R (W * y₀ + b₀)) - 1) ^ 2) + 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hWin_card,
            nsmul_eq_mul, mul_add]
          field_simp [hH_pos.ne']
      _ ≤ 2 * ε_var + 2 := by linarith only [hvar1]
      _ ≤ 4 := by linarith only [hε_le1]
  -- 3. Cauchy–Schwarz bound on the `Bad` contribution to `∑ zmodAvgGF (f y₀)`.
  have hBad_mass : (H : ℝ)⁻¹ * (∑ y₀ ∈ Bad, zmodAvgGF (f y₀)) ≤ δ := by
    have hf_le_ν : ∀ y₀ ∈ Win, zmodAvgGF (f y₀) ≤
        zmodAvgGF (gyMajorant m W N R (W * y₀ + b₀)) := fun y₀ hy₀ ↦ by
      rw [zmodAvgGF_def, zmodAvgGF_def]
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun x _ ↦ (hf_maj y₀ hy₀ x).2) hN_pos.le
    have hf_nn : ∀ y₀ ∈ Win, 0 ≤ zmodAvgGF (f y₀) := fun y₀ hy₀ ↦ by
      rw [zmodAvgGF_def]
      exact div_nonneg (Finset.sum_nonneg fun x _ ↦ (hf_maj y₀ hy₀ x).1) hN_pos.le
    have hcs := sq_sum_mul_le_swm Win (fun y₀ ↦ if y₀ ∈ Bad then (1 : ℝ) else 0)
      (fun y₀ ↦ zmodAvgGF (gyMajorant m W N R (W * y₀ + b₀)))
    have hfilt_eq : Win.filter (· ∈ Bad) = Bad := by
      ext y₀; simp only [Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(Finset.mem_filter.mp h).1, h⟩⟩
    have hlhs_cs : (∑ y₀ ∈ Win, (if y₀ ∈ Bad then (1 : ℝ) else 0) *
        zmodAvgGF (gyMajorant m W N R (W * y₀ + b₀))) =
        ∑ y₀ ∈ Bad, zmodAvgGF (gyMajorant m W N R (W * y₀ + b₀)) := by
      simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, hfilt_eq]
    have hrhs1_cs : (∑ y₀ ∈ Win, (if y₀ ∈ Bad then (1 : ℝ) else 0) ^ 2) = (Bad.card : ℝ) := by
      have hsq_ite : ∀ y₀, (if y₀ ∈ Bad then (1 : ℝ) else 0) ^ 2 =
          if y₀ ∈ Bad then (1 : ℝ) else 0 := fun y₀ ↦ by split_ifs <;> norm_num
      simp_rw [hsq_ite, ← Finset.sum_filter, hfilt_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hlhs_cs, hrhs1_cs] at hcs
    have hsq_avg : ((H : ℝ)⁻¹ * ∑ y₀ ∈ Bad, zmodAvgGF (gyMajorant m W N R (W * y₀ + b₀))) ^ 2 ≤
        δ₀ ^ 2 / 2 := by
      calc ((H : ℝ)⁻¹ * ∑ y₀ ∈ Bad, zmodAvgGF (gyMajorant m W N R (W * y₀ + b₀))) ^ 2
          = ((H : ℝ)⁻¹) ^ 2 * (∑ y₀ ∈ Bad, zmodAvgGF (gyMajorant m W N R (W * y₀ + b₀))) ^ 2 :=
            mul_pow _ _ 2
        _ ≤ ((H : ℝ)⁻¹) ^ 2 * ((Bad.card : ℝ) *
              ∑ y₀ ∈ Win, (zmodAvgGF (gyMajorant m W N R (W * y₀ + b₀))) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = ((Bad.card : ℝ) / (H : ℝ)) *
              ((H : ℝ)⁻¹ * ∑ y₀ ∈ Win, (zmodAvgGF (gyMajorant m W N R (W * y₀ + b₀))) ^ 2) := by
            field_simp [hH_pos.ne']
        _ ≤ (δ₀ ^ 2 / 8) * 4 := mul_le_mul hBad_frac hν_sq_avg
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by positivity)
        _ = δ₀ ^ 2 / 2 := by ring
    have hbad_ν_le : (H : ℝ)⁻¹ * ∑ y₀ ∈ Bad, zmodAvgGF (gyMajorant m W N R (W * y₀ + b₀)) ≤
        δ₀ := by
      by_contra hgt
      push Not at hgt
      have hsq_gt : δ₀ ^ 2 <
          ((H : ℝ)⁻¹ * ∑ y₀ ∈ Bad, zmodAvgGF (gyMajorant m W N R (W * y₀ + b₀))) ^ 2 :=
        pow_lt_pow_left₀ hgt hδ₀_pos.le (by norm_num)
      have hsq_pos : 0 < δ₀ ^ 2 := sq_pos_of_pos hδ₀_pos
      linarith only [hsq_avg, hsq_gt, hsq_pos]
    calc (H : ℝ)⁻¹ * ∑ y₀ ∈ Bad, zmodAvgGF (f y₀)
        ≤ (H : ℝ)⁻¹ * ∑ y₀ ∈ Bad, zmodAvgGF (gyMajorant m W N R (W * y₀ + b₀)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun y₀ hy₀ ↦ hf_le_ν y₀ (Finset.mem_filter.mp hy₀).1)
            (by positivity)
      _ ≤ δ₀ := hbad_ν_le
      _ ≤ δ := hδ₀_le_δ
  -- 4. Pigeonhole on `Good`: at least one `y₀ ∈ Good` satisfies `δ ≤ zmodAvgGF (f y₀)`.
  have hGood_mass : δ ≤ (H : ℝ)⁻¹ * ∑ y₀ ∈ Good, zmodAvgGF (f y₀) := by
    have hpart_win : ∑ y₀ ∈ Win, zmodAvgGF (f y₀) =
        (∑ y₀ ∈ Good, zmodAvgGF (f y₀)) + (∑ y₀ ∈ Bad, zmodAvgGF (f y₀)) :=
      (Finset.sum_filter_add_sum_filter_not Win
        (fun y₀ ↦ HasGenLinearFormsCond D T L η (gyMajorant m W N R (W * y₀ + b₀)))
        (fun y₀ ↦ zmodAvgGF (f y₀))).symm
    have hsplit : (H : ℝ)⁻¹ * ∑ y₀ ∈ Win, zmodAvgGF (f y₀) =
        (H : ℝ)⁻¹ * (∑ y₀ ∈ Good, zmodAvgGF (f y₀)) +
        (H : ℝ)⁻¹ * (∑ y₀ ∈ Bad, zmodAvgGF (f y₀)) := by
      rw [hpart_win, mul_add]
    linarith only [hf_avg, hBad_mass, hsplit]
  by_contra hno
  push Not at hno
  have hGood_sum_ge : δ * (H : ℝ) ≤ ∑ y₀ ∈ Good, zmodAvgGF (f y₀) := by
    have hmul := mul_le_mul_of_nonneg_right hGood_mass hH_pos.le
    rwa [mul_comm (_⁻¹), mul_assoc, inv_mul_cancel₀ hH_pos.ne', mul_one] at hmul
  by_cases hG_ne : Good.Nonempty
  · have hlt_sum : ∑ y₀ ∈ Good, zmodAvgGF (f y₀) < ∑ _y₀ ∈ Good, δ :=
      Finset.sum_lt_sum_of_nonempty hG_ne fun y₀ hy₀ ↦
        hno y₀ (Finset.mem_filter.mp hy₀).1 (Finset.mem_filter.mp hy₀).2
    rw [Finset.sum_const, nsmul_eq_mul] at hlt_sum
    have hG_le_H : (Good.card : ℝ) ≤ (H : ℝ) := by
      have hc : Good.card ≤ H := (Finset.card_filter_le _ _).trans_eq hWin_card
      exact_mod_cast hc
    have hle_δH : (Good.card : ℝ) * δ ≤ δ * (H : ℝ) := by
      calc (Good.card : ℝ) * δ = δ * (Good.card : ℝ) := mul_comm _ _
        _ ≤ δ * (H : ℝ) := mul_le_mul_of_nonneg_left hG_le_H hδ.le
    linarith only [hGood_sum_ge, hlt_sum, hle_δH]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hG_ne, Finset.sum_empty] at hGood_sum_ge
    exact not_lt_of_ge hGood_sum_ge (mul_pos hδ hH_pos)

end Dynamics
