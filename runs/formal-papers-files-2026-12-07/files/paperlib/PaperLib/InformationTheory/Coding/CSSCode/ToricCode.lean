/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.CSSCode.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# 2D Toric CSS Codes and Block-Interleaved CSS Codes

This module formalizes Kitaev's two-dimensional toric Calderbank–Shor–Steane (CSS) quantum
error-correcting code on the periodic square lattice `(ZMod q)^2` together with block-interleaved
CSS codes for burst-error correction:

1. **Block-interleaved CSS codes (`QuantumCoding.CSSCode.interleave`)**:
   block-diagonal `m`-fold interleaving of a CSS code `C : CSSCode Q C_X C_Z` on
   `Fin m × Q`, preserving `Commutes`, multiplying `logicalDim` by `m`, decomposing `zSyndrome`
   and `xSyndrome` blockwise, and correcting arbitrary `X`- or `Z`-burst errors whose blockwise
   weights lie strictly below `C.xDistENat / 2` or `C.zDistENat / 2`, respectively.
2. **2D Toric CSS code (`QuantumCoding.CSSCode.toricCode2D`)**:
   the `[[2q^2, 2, q]]` surface code on the `q × q` square torus `(ZMod q)^2` with qubits on
   horizontal and vertical edges `(ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)`, vertex star `X`-checks,
   and face plaquette `Z`-checks (`commutes_toricCode2D`, `card_toricCode2D_qubits`,
   `logicalDim_toricCode2D`, `zDistENat_toricCode2D`, `xDistENat_toricCode2D`,
   `dist_toricCode2D`).

## Main declarations

* `QuantumCoding.CSSCode.interleave`, `QuantumCoding.CSSCode.interleave_def`,
  `QuantumCoding.CSSCode.interleave_hX_apply`, `QuantumCoding.CSSCode.interleave_hZ_apply`,
  `QuantumCoding.CSSCode.Commutes.interleave`, `QuantumCoding.CSSCode.logicalDim_interleave`,
  `QuantumCoding.CSSCode.zSyndrome_interleave`, `QuantumCoding.CSSCode.xSyndrome_interleave`,
  `QuantumCoding.CSSCode.mem_zStabilizerCode_interleave_iff`,
  `QuantumCoding.CSSCode.mem_xStabilizerCode_interleave_iff`,
  `QuantumCoding.CSSCode.two_mul_hammingNorm_lt_xDistENat_implies_mem_xStabilizerCode`,
  `QuantumCoding.CSSCode.interleave_xBurst_correctable`,
  `QuantumCoding.CSSCode.interleave_zBurst_correctable`,
  `QuantumCoding.CSSCode.interleave_burst_correctable`.
* `QuantumCoding.CSSCode.toricCode2D`, `QuantumCoding.CSSCode.toricCode2D_def`,
  `QuantumCoding.CSSCode.toricCode2D_hX_apply_inl`,
  `QuantumCoding.CSSCode.toricCode2D_hX_apply_inr`,
  `QuantumCoding.CSSCode.toricCode2D_hZ_apply_inl`,
  `QuantumCoding.CSSCode.toricCode2D_hZ_apply_inr`,
  `QuantumCoding.CSSCode.commutes_toricCode2D`, `QuantumCoding.CSSCode.card_toricCode2D_qubits`,
  `QuantumCoding.CSSCode.logicalDim_toricCode2D`, `QuantumCoding.CSSCode.zDistENat_toricCode2D`,
  `QuantumCoding.CSSCode.xDistENat_toricCode2D`, `QuantumCoding.CSSCode.dist_toricCode2D`.

## References

* A. Yu. Kitaev, "Fault-tolerant quantum computation by anyons", *Ann. Physics* 303 (2003),
  no. 1, 2–30.
* E. Dennis, A. Kitaev, A. Landahl, and J. Preskill, "Topological quantum memory",
  *J. Math. Phys.* 43 (2002), no. 9, 4452–4505.
-/

public section

open Finset Matrix TauCeti

namespace QuantumCoding.CSSCode

/-! ### 1. Shared Discrete Circle, Linear-Algebra, and Slice-Counting Helpers -/

section InternalHelpers

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

private lemma sum_zmod_sub_one {q : ℕ} [NeZero q] (f : ZMod q → ZMod 2) :
    (∑ x : ZMod q, f (x - 1)) = ∑ x : ZMod q, f x :=
  Equiv.sum_comp (Equiv.subRight (1 : ZMod q)) f

private lemma sum_zmod_add_sub_one {q : ℕ} [NeZero q] (f : ZMod q → ZMod 2) :
    (∑ x : ZMod q, (f x + f (x - 1))) = 0 := by
  rw [Finset.sum_add_distrib, sum_zmod_sub_one, zmod2_add_self]

private lemma eq_zero_of_add_sub_one_eq_zero {q : ℕ} [NeZero q] (f : ZMod q → ZMod 2)
    (hstep : ∀ x : ZMod q, f x + f (x - 1) = 0) (x : ZMod q) :
    f x = f 0 := by
  have hnat : ∀ n : ℕ, f (n : ZMod q) = f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsub : ((n + 1 : ℕ) : ZMod q) - 1 = (n : ZMod q) := by
        push_cast
        ring
      have h0 := hstep ((n + 1 : ℕ) : ZMod q)
      rw [hsub, ih] at h0
      exact zmod2_eq_of_add_eq_zero h0
  rw [← ZMod.natCast_zmod_val x]
  exact hnat x.val

private lemma sum_range_zmod_eq_sum {q : ℕ} [NeZero q] (g : ZMod q → ZMod 2) :
    (∑ k ∈ Finset.range q, g (k : ZMod q)) = ∑ z : ZMod q, g z := by
  refine Finset.sum_bij (fun k _ ↦ (k : ZMod q)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    (fun _ _ ↦ rfl)
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  · intro z _
    exact ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩

private lemma exists_prefix_add_next_eq {q : ℕ} [NeZero q] {g : ZMod q → ZMod 2}
    (hg : ∑ z : ZMod q, g z = 0) :
    ∃ a : ZMod q → ZMod 2, ∀ y : ZMod q, a y + a (y + 1) = g y := by
  refine ⟨fun x : ZMod q ↦ ∑ k ∈ Finset.range x.val, g (k : ZMod q), fun y ↦ ?_⟩
  dsimp only
  have hylt : y.val < q := ZMod.val_lt y
  by_cases hlt : y.val + 1 < q
  · have h1val : (1 : ZMod q).val = 1 := ZMod.val_one'' (by omega)
    have hy1 : (y + 1).val = y.val + 1 := by
      rw [ZMod.val_add, h1val, Nat.mod_eq_of_lt hlt]
    rw [hy1, Finset.sum_range_succ, ZMod.natCast_zmod_val, ← add_assoc, zmod2_add_self, zero_add]
  · have hyeq : y.val + 1 = q := by omega
    have hy1_zero : y + 1 = 0 := by
      rw [← ZMod.natCast_zmod_val y]
      have hcast : ((y.val : ℕ) : ZMod q) + 1 = ((y.val + 1 : ℕ) : ZMod q) := by push_cast; rfl
      rw [hcast, hyeq, ZMod.natCast_self]
    rw [hy1_zero, ZMod.val_zero, Finset.range_zero, Finset.sum_empty, add_zero]
    have hfull : (∑ k ∈ Finset.range y.val, g (k : ZMod q)) + g y =
        ∑ k ∈ Finset.range q, g (k : ZMod q) := by
      nth_rw 2 [← ZMod.natCast_zmod_val y]
      rw [← Finset.sum_range_succ, hyeq]
    rw [sum_range_zmod_eq_sum, hg] at hfull
    exact zmod2_eq_of_add_eq_zero hfull

private lemma exists_prefix_add_prev_eq {q : ℕ} [NeZero q] {g : ZMod q → ZMod 2}
    (hg : ∑ z : ZMod q, g z = 0) :
    ∃ f : ZMod q → ZMod 2, ∀ x : ZMod q, f x + f (x - 1) = g x := by
  obtain ⟨a, ha⟩ := exists_prefix_add_next_eq hg
  refine ⟨fun x ↦ a (x + 1), fun x ↦ ?_⟩
  dsimp only
  have hsub : (x - 1) + 1 = x := sub_add_cancel x 1
  rw [hsub, add_comm]
  exact ha x

private lemma finrank_ker_eq_of_surj_quot {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {K₁ K₂ : Submodule (ZMod 2) V} (hle : K₁ ≤ K₂) {k : ℕ}
    (Φ : K₂ →ₗ[ZMod 2] (Fin k → ZMod 2))
    (hsub : K₁.comap K₂.subtype ≤ LinearMap.ker Φ)
    (hsurj : Function.Surjective Φ)
    (hdim : Module.finrank (ZMod 2) K₂ = Module.finrank (ZMod 2) K₁ + k) :
    LinearMap.ker Φ = K₁.comap K₂.subtype := by
  have hrange : Module.finrank (ZMod 2) (LinearMap.range Φ) = k := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hrange, hdim] at hrk
  have hcomap_map : (K₁.comap K₂.subtype).map K₂.subtype = K₁ := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right hle]
  have hfin_comap : Module.finrank (ZMod 2) (K₁.comap K₂.subtype) =
      Module.finrank (ZMod 2) K₁ := by
    rw [(Submodule.equivMapOfInjective K₂.subtype K₂.injective_subtype
      (K₁.comap K₂.subtype)).finrank_eq, hcomap_map]
  refine (Submodule.eq_of_le_of_finrank_le hsub ?_).symm
  omega

private lemma card_slices_le_hammingNorm {Q α β : Type*} [Fintype Q] [Fintype α] [Fintype β]
    (w : Q → ZMod 2) (ι : α × β ↪ Q)
    (hslice : ∀ a : α, (∑ b : β, w (ι (a, b))) ≠ 0) :
    Fintype.card α ≤ hammingNorm w := by
  classical
  have hex : ∀ a : α, ∃ b : β, w (ι (a, b)) ≠ 0 := fun a ↦ by
    obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hslice a)
    exact ⟨b, hb⟩
  choose b hb using hex
  let g : α → Q := fun a ↦ ι (a, b a)
  have hginj : Function.Injective g := by
    intro a₁ a₂ h
    have hp := ι.injective h
    exact (Prod.mk.inj hp).1
  have hmap : (Finset.univ : Finset α).image g ⊆ support w := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨a, _, rfl⟩
    rw [mem_support_iff]
    exact hb a
  calc
    Fintype.card α = (Finset.univ : Finset α).card := (Finset.card_univ).symm
    _ = ((Finset.univ : Finset α).image g).card := (Finset.card_image_of_injective _ hginj).symm
    _ ≤ (support w).card := Finset.card_le_card hmap
    _ = hammingNorm w := card_support_eq_hammingNorm w

end InternalHelpers

/-! ### 2. Block-Interleaved CSS Codes -/

section BlockInterleave

/-- Block-diagonal `m`-fold interleaving of a CSS code `C : CSSCode Q C_X C_Z` on qubit index
set `Fin m × Q`. Each block `j : Fin m` carries an independent copy of `C`. -/
@[expose] def interleave {Q C_X C_Z : Type*} (m : ℕ) (C : CSSCode Q C_X C_Z) :
    CSSCode (Fin m × Q) (Fin m × C_X) (Fin m × C_Z) where
  hX := Matrix.of fun (j₁, cx) (j₂, q) ↦ if j₁ = j₂ then C.hX cx q else 0
  hZ := Matrix.of fun (j₁, cz) (j₂, q) ↦ if j₁ = j₂ then C.hZ cz q else 0

/-- Definitional expansion of `QuantumCoding.CSSCode.interleave`. -/
theorem interleave_def {Q C_X C_Z : Type*} (m : ℕ) (C : CSSCode Q C_X C_Z) :
    C.interleave m =
      { hX := Matrix.of fun (j₁, cx) (j₂, q) ↦ if j₁ = j₂ then C.hX cx q else 0
        hZ := Matrix.of fun (j₁, cz) (j₂, q) ↦ if j₁ = j₂ then C.hZ cz q else 0 } :=
  rfl

/-- Entrywise evaluation of `(C.interleave m).hX`. -/
@[simp, grind =]
theorem interleave_hX_apply {Q C_X C_Z : Type*} (m : ℕ) (C : CSSCode Q C_X C_Z)
    (j₁ : Fin m) (cx : C_X) (j₂ : Fin m) (q : Q) :
    (C.interleave m).hX (j₁, cx) (j₂, q) = if j₁ = j₂ then C.hX cx q else 0 :=
  rfl

/-- Entrywise evaluation of `(C.interleave m).hZ`. -/
@[simp, grind =]
theorem interleave_hZ_apply {Q C_X C_Z : Type*} (m : ℕ) (C : CSSCode Q C_X C_Z)
    (j₁ : Fin m) (cz : C_Z) (j₂ : Fin m) (q : Q) :
    (C.interleave m).hZ (j₁, cz) (j₂, q) = if j₁ = j₂ then C.hZ cz q else 0 :=
  rfl

/-- Block interleaving preserves CSS commutativity. -/
theorem Commutes.interleave {Q C_X C_Z : Type*} [Fintype Q]
    {C : CSSCode Q C_X C_Z} (hC : C.Commutes) (m : ℕ) :
    (C.interleave m).Commutes := by
  rw [commutes_iff_dotProduct] at hC ⊢
  intro ⟨j₁, cx⟩ ⟨j₂, cz⟩
  simp only [dotProduct, Matrix.row_apply, interleave_hX_apply, interleave_hZ_apply,
    Fintype.sum_prod_type]
  by_cases hj : j₁ = j₂
  · subst hj
    rw [Finset.sum_eq_single j₁]
    · simpa [dotProduct, Matrix.row_apply] using hC cx cz
    · intro j _ hne
      simp [Ne.symm hne]
    · intro hmem
      exact absurd (Finset.mem_univ j₁) hmem
  · simp [hj]

/-- The `Z`-syndrome of `e` under `C.interleave m` evaluates `C.zSyndrome` blockwise. -/
@[simp, grind =]
theorem zSyndrome_interleave {Q C_X C_Z : Type*} [Fintype Q]
    (C : CSSCode Q C_X C_Z) (m : ℕ) (e : Fin m × Q → ZMod 2) (j : Fin m) (cx : C_X) :
    (C.interleave m).zSyndrome e (j, cx) = C.zSyndrome (fun q ↦ e (j, q)) cx := by
  simp only [zSyndrome_def, Matrix.mulVec_apply, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hne
    simp [Ne.symm hne]
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem

/-- The `X`-syndrome of `e` under `C.interleave m` evaluates `C.xSyndrome` blockwise. -/
@[simp, grind =]
theorem xSyndrome_interleave {Q C_X C_Z : Type*} [Fintype Q]
    (C : CSSCode Q C_X C_Z) (m : ℕ) (e : Fin m × Q → ZMod 2) (j : Fin m) (cz : C_Z) :
    (C.interleave m).xSyndrome e (j, cz) = C.xSyndrome (fun q ↦ e (j, q)) cz := by
  simp only [xSyndrome_def, Matrix.mulVec_apply, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hne
    simp [Ne.symm hne]
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem

/-- Blockwise membership characterization for `(C.interleave m).xStabilizerCode`. -/
theorem mem_xStabilizerCode_interleave_iff {Q C_X C_Z : Type*} [Fintype C_X]
    (C : CSSCode Q C_X C_Z) (m : ℕ) (v : Fin m × Q → ZMod 2) :
    v ∈ (C.interleave m).xStabilizerCode ↔ ∀ j : Fin m, (fun q ↦ v (j, q)) ∈ C.xStabilizerCode := by
  simp only [mem_xStabilizerCode_iff]
  constructor
  · rintro ⟨a, rfl⟩ j
    refine ⟨fun cx ↦ a (j, cx), ?_⟩
    ext q
    simp only [Matrix.vecMul, dotProduct, interleave_hX_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hne
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  · intro h
    choose a ha using h
    refine ⟨fun p ↦ a p.1 p.2, ?_⟩
    ext ⟨j, q⟩
    simp only [Matrix.vecMul, dotProduct, interleave_hX_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · simpa [Matrix.vecMul, dotProduct] using congrFun (ha j) q
    · intro j' _ hne
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem

/-- Blockwise membership characterization for `(C.interleave m).zStabilizerCode`. -/
theorem mem_zStabilizerCode_interleave_iff {Q C_X C_Z : Type*} [Fintype C_Z]
    (C : CSSCode Q C_X C_Z) (m : ℕ) (v : Fin m × Q → ZMod 2) :
    v ∈ (C.interleave m).zStabilizerCode ↔ ∀ j : Fin m, (fun q ↦ v (j, q)) ∈ C.zStabilizerCode := by
  simp only [mem_zStabilizerCode_iff]
  constructor
  · rintro ⟨a, rfl⟩ j
    refine ⟨fun cz ↦ a (j, cz), ?_⟩
    ext q
    simp only [Matrix.vecMul, dotProduct, interleave_hZ_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hne
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  · intro h
    choose a ha using h
    refine ⟨fun p ↦ a p.1 p.2, ?_⟩
    ext ⟨j, q⟩
    simp only [Matrix.vecMul, dotProduct, interleave_hZ_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · simpa [Matrix.vecMul, dotProduct] using congrFun (ha j) q
    · intro j' _ hne
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem

private lemma mem_zNormalizerCode_interleave_iff {Q C_X C_Z : Type*} [Fintype Q]
    (C : CSSCode Q C_X C_Z) (m : ℕ) (v : Fin m × Q → ZMod 2) :
    v ∈ (C.interleave m).zNormalizerCode ↔ ∀ j : Fin m, (fun q ↦ v (j, q)) ∈ C.zNormalizerCode := by
  simp only [mem_zNormalizerCode_iff_zSyndrome, funext_iff, Prod.forall, zSyndrome_interleave,
    Pi.zero_apply]

private lemma mem_xNormalizerCode_interleave_iff {Q C_X C_Z : Type*} [Fintype Q]
    (C : CSSCode Q C_X C_Z) (m : ℕ) (v : Fin m × Q → ZMod 2) :
    v ∈ (C.interleave m).xNormalizerCode ↔ ∀ j : Fin m, (fun q ↦ v (j, q)) ∈ C.xNormalizerCode := by
  simp only [mem_xNormalizerCode_iff_xSyndrome, funext_iff, Prod.forall, xSyndrome_interleave,
    Pi.zero_apply]

private noncomputable def interleaveZNormalizerEquiv {Q C_X C_Z : Type*} [Fintype Q]
    (C : CSSCode Q C_X C_Z) (m : ℕ) :
    (C.interleave m).zNormalizerCode ≃ₗ[ZMod 2] (Fin m → C.zNormalizerCode) where
  toFun v j := ⟨fun q ↦ v.1 (j, q), (mem_zNormalizerCode_interleave_iff C m v.1).mp v.2 j⟩
  invFun f := ⟨fun p ↦ (f p.1).1 p.2,
    (mem_zNormalizerCode_interleave_iff C m _).mpr fun j ↦ (f j).2⟩
  left_inv v := by ext ⟨j, q⟩; rfl
  right_inv f := by ext j q; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def interleaveXNormalizerEquiv {Q C_X C_Z : Type*} [Fintype Q]
    (C : CSSCode Q C_X C_Z) (m : ℕ) :
    (C.interleave m).xNormalizerCode ≃ₗ[ZMod 2] (Fin m → C.xNormalizerCode) where
  toFun v j := ⟨fun q ↦ v.1 (j, q), (mem_xNormalizerCode_interleave_iff C m v.1).mp v.2 j⟩
  invFun f := ⟨fun p ↦ (f p.1).1 p.2,
    (mem_xNormalizerCode_interleave_iff C m _).mpr fun j ↦ (f j).2⟩
  left_inv v := by ext ⟨j, q⟩; rfl
  right_inv f := by ext j q; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The logical dimension of `C.interleave m` equals `m * C.logicalDim`. -/
theorem logicalDim_interleave {Q C_X C_Z : Type*} [Fintype Q]
    (C : CSSCode Q C_X C_Z) (m : ℕ) :
    (C.interleave m).logicalDim = m * C.logicalDim := by
  have hfinZ : Module.finrank (ZMod 2) (C.interleave m).zNormalizerCode =
      m * Module.finrank (ZMod 2) C.zNormalizerCode := by
    rw [(interleaveZNormalizerEquiv C m).finrank_eq, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hfinX : Module.finrank (ZMod 2) (C.interleave m).xNormalizerCode =
      m * Module.finrank (ZMod 2) C.xNormalizerCode := by
    rw [(interleaveXNormalizerEquiv C m).finrank_eq, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [zNormalizerCode_def, zNormalizerCode_def, Matrix.finrank_checkedBy,
    Matrix.finrank_checkedBy, Fintype.card_prod, Fintype.card_fin] at hfinZ
  rw [xNormalizerCode_def, xNormalizerCode_def, Matrix.finrank_checkedBy,
    Matrix.finrank_checkedBy, Fintype.card_prod, Fintype.card_fin] at hfinX
  have hleX : (C.interleave m).hX.rank ≤ m * Fintype.card Q := by
    simpa [Fintype.card_prod, Fintype.card_fin] using Matrix.rank_le_card_width (C.interleave m).hX
  have hleZ : (C.interleave m).hZ.rank ≤ m * Fintype.card Q := by
    simpa [Fintype.card_prod, Fintype.card_fin] using Matrix.rank_le_card_width (C.interleave m).hZ
  have hleX0 : C.hX.rank ≤ Fintype.card Q := Matrix.rank_le_card_width C.hX
  have hleZ0 : C.hZ.rank ≤ Fintype.card Q := Matrix.rank_le_card_width C.hZ
  have hrankX : (C.interleave m).hX.rank = m * C.hX.rank := by
    rw [Nat.mul_sub_left_distrib] at hfinZ
    have hmul : m * C.hX.rank ≤ m * Fintype.card Q := Nat.mul_le_mul_left m hleX0
    omega
  have hrankZ : (C.interleave m).hZ.rank = m * C.hZ.rank := by
    rw [Nat.mul_sub_left_distrib] at hfinX
    have hmul : m * C.hZ.rank ≤ m * Fintype.card Q := Nat.mul_le_mul_left m hleZ0
    omega
  rw [logicalDim_def, logicalDim_def, Fintype.card_prod, Fintype.card_fin, hrankX, hrankZ,
    Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]

/-- **Degenerate `X`-error equivalence**: if two `X`-errors `e₁, e₂` have the same `X`-syndrome
and each has weight strictly less than `C.xDistENat / 2` (`2 * hammingNorm < C.xDistENat`), then
their difference `e₁ - e₂` lies in `C.xStabilizerCode`. -/
theorem two_mul_hammingNorm_lt_xDistENat_implies_mem_xStabilizerCode {Q C_X C_Z : Type*}
    [Fintype Q] [Fintype C_X] {C : CSSCode Q C_X C_Z} {e₁ e₂ : Q → ZMod 2}
    (hsyn : C.xSyndrome e₁ = C.xSyndrome e₂)
    (h1 : 2 * (hammingNorm e₁ : ℕ∞) < C.xDistENat)
    (h2 : 2 * (hammingNorm e₂ : ℕ∞) < C.xDistENat) :
    e₁ - e₂ ∈ C.xStabilizerCode := by
  have hker : e₁ - e₂ ∈ C.xNormalizerCode := by
    rw [mem_xNormalizerCode_iff_xSyndrome, xSyndrome_def, Matrix.mulVec_sub,
      ← xSyndrome_def, ← xSyndrome_def, hsyn, sub_self]
  have hsub_eq : e₁ - e₂ = e₁ + e₂ := by
    ext i
    exact zmod2_sub_eq_add (e₁ i) (e₂ i)
  have hsum_le : hammingNorm (e₁ - e₂) ≤ hammingNorm e₁ + hammingNorm e₂ := by
    rw [hsub_eq, ← card_support_eq_hammingNorm, ← card_support_eq_hammingNorm,
      ← card_support_eq_hammingNorm]
    exact card_support_add_le e₁ e₂
  have hlt : (hammingNorm (e₁ - e₂) : ℕ∞) < C.xDistENat := by
    cases hd : C.xDistENat with
    | top => exact ENat.natCast_lt_top _
    | coe d =>
      rw [hd] at h1 h2
      norm_cast at h1 h2 ⊢
      omega
  by_contra hnot
  exact absurd (xDistENat_le_hammingNorm hker hnot) (not_le_of_gt hlt)

/-- **Burst-error correctability for `C.interleave m`**: if two error vectors `e₁, e₂` on
`Fin m × Q` have matching `Z`- and `X`-syndromes under `C.interleave m` and each block `j : Fin m`
carries weight strictly less than `C.distENat / 2`, then `e₁ - e₂` lies in both
`(C.interleave m).xStabilizerCode` and `(C.interleave m).zStabilizerCode`. -/
theorem interleave_burst_correctable {Q C_X C_Z : Type*} [Fintype Q]
    [Fintype C_X] [Fintype C_Z] {C : CSSCode Q C_X C_Z} (m : ℕ)
    {e₁ e₂ : Fin m × Q → ZMod 2}
    (hz : (C.interleave m).zSyndrome e₁ = (C.interleave m).zSyndrome e₂)
    (hx : (C.interleave m).xSyndrome e₁ = (C.interleave m).xSyndrome e₂)
    (h1 : ∀ j : Fin m, 2 * (hammingNorm (fun q ↦ e₁ (j, q)) : ℕ∞) < C.distENat)
    (h2 : ∀ j : Fin m, 2 * (hammingNorm (fun q ↦ e₂ (j, q)) : ℕ∞) < C.distENat) :
    e₁ - e₂ ∈ (C.interleave m).xStabilizerCode ∧
      e₁ - e₂ ∈ (C.interleave m).zStabilizerCode := by
  refine ⟨(mem_xStabilizerCode_interleave_iff C m _).mpr fun j ↦ ?_,
    (mem_zStabilizerCode_interleave_iff C m _).mpr fun j ↦ ?_⟩
  · have hxj : C.xSyndrome (fun q ↦ e₁ (j, q)) = C.xSyndrome (fun q ↦ e₂ (j, q)) := by
      ext cz
      have h := congrFun hx (j, cz)
      simpa using h
    have h1x : 2 * (hammingNorm (fun q ↦ e₁ (j, q)) : ℕ∞) < C.xDistENat :=
      lt_of_lt_of_le (h1 j) (min_le_left _ _)
    have h2x : 2 * (hammingNorm (fun q ↦ e₂ (j, q)) : ℕ∞) < C.xDistENat :=
      lt_of_lt_of_le (h2 j) (min_le_left _ _)
    exact two_mul_hammingNorm_lt_xDistENat_implies_mem_xStabilizerCode hxj h1x h2x
  · have hzj : C.zSyndrome (fun q ↦ e₁ (j, q)) = C.zSyndrome (fun q ↦ e₂ (j, q)) := by
      ext cx
      have h := congrFun hz (j, cx)
      simpa using h
    have h1z : 2 * (hammingNorm (fun q ↦ e₁ (j, q)) : ℕ∞) < C.zDistENat :=
      lt_of_lt_of_le (h1 j) (min_le_right _ _)
    have h2z : 2 * (hammingNorm (fun q ↦ e₂ (j, q)) : ℕ∞) < C.zDistENat :=
      lt_of_lt_of_le (h2 j) (min_le_right _ _)
    exact two_mul_hammingNorm_lt_zDistENat_implies_mem_zStabilizerCode hzj h1z h2z

end BlockInterleave

/-! ### 3. 2D Toric CSS Code -/

section ToricCode2D

/-- Kitaev's 2D toric CSS code on the `q × q` square torus `ZMod q × ZMod q`, with qubits on
horizontal (`.inl`) and vertical (`.inr`) edges, vertex star `X`-checks, and face plaquette
`Z`-checks. -/
@[expose] def toricCode2D (q : ℕ) :
    CSSCode ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)) (ZMod q × ZMod q) (ZMod q × ZMod q) where
  hX := Matrix.of fun (vx, vy) ↦ fun
    | .inl (ex, ey) =>
      (if ex = vx ∧ ey = vy then 1 else 0) + (if ex + 1 = vx ∧ ey = vy then 1 else 0)
    | .inr (ex, ey) =>
      (if ex = vx ∧ ey = vy then 1 else 0) + (if ex = vx ∧ ey + 1 = vy then 1 else 0)
  hZ := Matrix.of fun (fx, fy) ↦ fun
    | .inl (ex, ey) =>
      (if ex = fx ∧ ey = fy then 1 else 0) + (if ex = fx ∧ ey = fy + 1 then 1 else 0)
    | .inr (ex, ey) =>
      (if ex = fx ∧ ey = fy then 1 else 0) + (if ex = fx + 1 ∧ ey = fy then 1 else 0)

/-- Definitional expansion of `QuantumCoding.CSSCode.toricCode2D`. -/
theorem toricCode2D_def (q : ℕ) :
    toricCode2D q =
      { hX := Matrix.of fun (vx, vy) ↦ fun
          | .inl (ex, ey) =>
            (if ex = vx ∧ ey = vy then 1 else 0) + (if ex + 1 = vx ∧ ey = vy then 1 else 0)
          | .inr (ex, ey) =>
            (if ex = vx ∧ ey = vy then 1 else 0) + (if ex = vx ∧ ey + 1 = vy then 1 else 0)
        hZ := Matrix.of fun (fx, fy) ↦ fun
          | .inl (ex, ey) =>
            (if ex = fx ∧ ey = fy then 1 else 0) + (if ex = fx ∧ ey = fy + 1 then 1 else 0)
          | .inr (ex, ey) =>
            (if ex = fx ∧ ey = fy then 1 else 0) + (if ex = fx + 1 ∧ ey = fy then 1 else 0) } :=
  rfl

/-- Evaluation of `(toricCode2D q).hX` on horizontal edges `.inl (ex, ey)`. -/
@[simp, grind =]
theorem toricCode2D_hX_apply_inl (q : ℕ) (vx vy ex ey : ZMod q) :
    (toricCode2D q).hX (vx, vy) (.inl (ex, ey)) =
      (if ex = vx ∧ ey = vy then 1 else 0) + (if ex + 1 = vx ∧ ey = vy then 1 else 0) :=
  rfl

/-- Evaluation of `(toricCode2D q).hX` on vertical edges `.inr (ex, ey)`. -/
@[simp, grind =]
theorem toricCode2D_hX_apply_inr (q : ℕ) (vx vy ex ey : ZMod q) :
    (toricCode2D q).hX (vx, vy) (.inr (ex, ey)) =
      (if ex = vx ∧ ey = vy then 1 else 0) + (if ex = vx ∧ ey + 1 = vy then 1 else 0) :=
  rfl

/-- Evaluation of `(toricCode2D q).hZ` on horizontal edges `.inl (ex, ey)`. -/
@[simp, grind =]
theorem toricCode2D_hZ_apply_inl (q : ℕ) (fx fy ex ey : ZMod q) :
    (toricCode2D q).hZ (fx, fy) (.inl (ex, ey)) =
      (if ex = fx ∧ ey = fy then 1 else 0) + (if ex = fx ∧ ey = fy + 1 then 1 else 0) :=
  rfl

/-- Evaluation of `(toricCode2D q).hZ` on vertical edges `.inr (ex, ey)`. -/
@[simp, grind =]
theorem toricCode2D_hZ_apply_inr (q : ℕ) (fx fy ex ey : ZMod q) :
    (toricCode2D q).hZ (fx, fy) (.inr (ex, ey)) =
      (if ex = fx ∧ ey = fy then 1 else 0) + (if ex = fx + 1 ∧ ey = fy then 1 else 0) :=
  rfl

/-- The number of physical qubits of `toricCode2D q` is `2 * q ^ 2`. -/
theorem card_toricCode2D_qubits (q : ℕ) [NeZero q] :
    Fintype.card ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)) = 2 * q ^ 2 := by
  simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card]
  ring

/-- `toricCode2D q` satisfies CSS commutativity (`hX * hZᵀ = 0`). -/
theorem commutes_toricCode2D (q : ℕ) [NeZero q] : (toricCode2D q).Commutes := by
  rw [commutes_iff_dotProduct]
  intro ⟨vx, vy⟩ ⟨fx, fy⟩
  simp only [dotProduct, Matrix.row_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
    toricCode2D_hX_apply_inl, toricCode2D_hX_apply_inr,
    toricCode2D_hZ_apply_inl, toricCode2D_hZ_apply_inr]
  have hL : (∑ ex : ZMod q, ∑ ey : ZMod q,
      ((if ex = vx ∧ ey = vy then (1 : ZMod 2) else 0) +
        (if ex + 1 = vx ∧ ey = vy then 1 else 0)) *
      ((if ex = fx ∧ ey = fy then 1 else 0) +
        (if ex = fx ∧ ey = fy + 1 then 1 else 0))) =
      ((if fx = vx ∧ fy = vy then (1 : ZMod 2) else 0) +
        (if fx + 1 = vx ∧ fy = vy then 1 else 0)) +
      ((if fx = vx ∧ fy + 1 = vy then 1 else 0) +
        (if fx + 1 = vx ∧ fy + 1 = vy then 1 else 0)) := by
    rw [Finset.sum_eq_single fx]
    · simp only [true_and, mul_add, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ fy,
        Finset.sum_ite_eq' Finset.univ (fy + 1)]
      simp only [Finset.mem_univ, ↓reduceIte]
    · intro ex _ hne
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ fx) hmem
  have hR : (∑ ex : ZMod q, ∑ ey : ZMod q,
      ((if ex = vx ∧ ey = vy then (1 : ZMod 2) else 0) +
        (if ex = vx ∧ ey + 1 = vy then 1 else 0)) *
      ((if ex = fx ∧ ey = fy then 1 else 0) +
        (if ex = fx + 1 ∧ ey = fy then 1 else 0))) =
      ((if fx = vx ∧ fy = vy then (1 : ZMod 2) else 0) +
        (if fx + 1 = vx ∧ fy = vy then 1 else 0)) +
      ((if fx = vx ∧ fy + 1 = vy then 1 else 0) +
        (if fx + 1 = vx ∧ fy + 1 = vy then 1 else 0)) := by
    rw [Finset.sum_comm, Finset.sum_eq_single fy]
    · simp only [and_true, mul_add, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ fx,
        Finset.sum_ite_eq' Finset.univ (fx + 1)]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    · intro ey _ hne
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ fy) hmem
  rw [hL, hR]
  exact zmod2_add_self _

private lemma toric2D_hX_mulVec_apply {q : ℕ} [NeZero q]
    (v : (ZMod q × ZMod q) ⊕ (ZMod q × ZMod q) → ZMod 2) (vx vy : ZMod q) :
    ((toricCode2D q).hX *ᵥ v) (vx, vy) =
      v (.inl (vx, vy)) + v (.inl (vx - 1, vy)) + v (.inr (vx, vy)) + v (.inr (vx, vy - 1)) := by
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, toricCode2D_hX_apply_inl, toricCode2D_hX_apply_inr]
  have h1 : (∑ ex : ZMod q, ∑ ey : ZMod q,
      (if ex = vx ∧ ey = vy then (1 : ZMod 2) else 0) * v (.inl (ex, ey))) =
      v (.inl (vx, vy)) := by
    rw [Finset.sum_eq_single vx]
    · simp
    · intro ex _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ vx) hmem
  have h2 : (∑ ex : ZMod q, ∑ ey : ZMod q,
      (if ex + 1 = vx ∧ ey = vy then (1 : ZMod 2) else 0) * v (.inl (ex, ey))) =
      v (.inl (vx - 1, vy)) := by
    rw [Finset.sum_eq_single (vx - 1)]
    · simp
    · intro ex _ hne
      have hne' : ex + 1 ≠ vx := fun h ↦ hne (eq_sub_of_add_eq h)
      simp [hne']
    · intro hmem; exact absurd (Finset.mem_univ (vx - 1)) hmem
  have h3 : (∑ ex : ZMod q, ∑ ey : ZMod q,
      (if ex = vx ∧ ey = vy then (1 : ZMod 2) else 0) * v (.inr (ex, ey))) =
      v (.inr (vx, vy)) := by
    rw [Finset.sum_eq_single vx]
    · simp
    · intro ex _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ vx) hmem
  have h4 : (∑ ex : ZMod q, ∑ ey : ZMod q,
      (if ex = vx ∧ ey + 1 = vy then (1 : ZMod 2) else 0) * v (.inr (ex, ey))) =
      v (.inr (vx, vy - 1)) := by
    rw [Finset.sum_eq_single vx]
    · simp only [true_and]
      rw [Finset.sum_eq_single (vy - 1)]
      · simp
      · intro ey _ hne
        have hne' : ey + 1 ≠ vy := fun h ↦ hne (eq_sub_of_add_eq h)
        simp [hne']
      · intro hmem; exact absurd (Finset.mem_univ (vy - 1)) hmem
    · intro ex _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ vx) hmem
  simp only [add_mul, Finset.sum_add_distrib, h1, h2, h3, h4, add_assoc]

private lemma toric2D_vecMul_hZ_inl {q : ℕ} [NeZero q]
    (a : ZMod q × ZMod q → ZMod 2) (ex ey : ZMod q) :
    (a ᵥ* (toricCode2D q).hZ) (.inl (ex, ey)) = a (ex, ey) + a (ex, ey - 1) := by
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, toricCode2D_hZ_apply_inl,
    mul_add, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single ex]
  · simp only [true_and, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single ey, Finset.sum_eq_single (ey - 1)]
    · simp
    · intro fy _ hne
      have hne' : ey ≠ fy + 1 := fun h ↦ hne (eq_sub_of_add_eq h.symm)
      simp [hne']
    · intro hmem; exact absurd (Finset.mem_univ (ey - 1)) hmem
    · intro fy _ hne; simp [Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_univ ey) hmem
  · intro fx _ hne; simp [Ne.symm hne]
  · intro hmem; exact absurd (Finset.mem_univ ex) hmem

private lemma toric2D_vecMul_hZ_inr {q : ℕ} [NeZero q]
    (a : ZMod q × ZMod q → ZMod 2) (ex ey : ZMod q) :
    (a ᵥ* (toricCode2D q).hZ) (.inr (ex, ey)) = a (ex, ey) + a (ex - 1, ey) := by
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, toricCode2D_hZ_apply_inr,
    mul_add, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm, Finset.sum_eq_single ey]
  · simp only [and_true, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single ex, Finset.sum_eq_single (ex - 1)]
    · simp
    · intro fx _ hne
      have hne' : ex ≠ fx + 1 := fun h ↦ hne (eq_sub_of_add_eq h.symm)
      simp [hne']
    · intro hmem; exact absurd (Finset.mem_univ (ex - 1)) hmem
    · intro fx _ hne; simp [Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_univ ex) hmem
  · intro fy _ hne; simp [Ne.symm hne]
  · intro hmem; exact absurd (Finset.mem_univ ey) hmem

private def toric2DDualQubit (q : ℕ) :
    ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)) ≃ ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)) where
  toFun
    | .inl (x, y) => .inr (-x, -y)
    | .inr (x, y) => .inl (-x, -y)
  invFun
    | .inl (x, y) => .inr (-x, -y)
    | .inr (x, y) => .inl (-x, -y)
  left_inv := by rintro (⟨x, y⟩ | ⟨x, y⟩) <;> simp
  right_inv := by rintro (⟨x, y⟩ | ⟨x, y⟩) <;> simp

private def toric2DDualCheck (q : ℕ) : (ZMod q × ZMod q) ≃ (ZMod q × ZMod q) where
  toFun p := (-p.1, -p.2)
  invFun p := (-p.1, -p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private lemma toric2D_hZ_submatrix_eq_hX (q : ℕ) :
    (toricCode2D q).hZ.submatrix (toric2DDualCheck q) (toric2DDualQubit q) =
      (toricCode2D q).hX := by
  ext ⟨vx, vy⟩ (⟨ex, ey⟩ | ⟨ex, ey⟩)
  · simp only [Matrix.submatrix_apply, toric2DDualCheck, toric2DDualQubit, Equiv.coe_fn_mk,
      toricCode2D_hZ_apply_inr, toricCode2D_hX_apply_inl]
    have h1 : (-ex = -vx ∧ -ey = -vy) ↔ (ex = vx ∧ ey = vy) := by
      rw [neg_inj, neg_inj]
    have h2 : (-ex = -vx + 1 ∧ -ey = -vy) ↔ (ex + 1 = vx ∧ ey = vy) := by
      refine and_congr ?_ neg_inj
      constructor
      · intro h; calc ex + 1 = -(-ex) + 1 := by ring
          _ = -(-vx + 1) + 1 := by rw [h]
          _ = vx := by ring
      · intro h; calc -ex = -(ex + 1) + 1 := by ring
          _ = -vx + 1 := by rw [h]
    simp only [h1, h2]
  · simp only [Matrix.submatrix_apply, toric2DDualCheck, toric2DDualQubit, Equiv.coe_fn_mk,
      toricCode2D_hZ_apply_inl, toricCode2D_hX_apply_inr]
    have h1 : (-ex = -vx ∧ -ey = -vy) ↔ (ex = vx ∧ ey = vy) := by
      rw [neg_inj, neg_inj]
    have h2 : (-ex = -vx ∧ -ey = -vy + 1) ↔ (ex = vx ∧ ey + 1 = vy) := by
      refine and_congr neg_inj ?_
      constructor
      · intro h; calc ey + 1 = -(-ey) + 1 := by ring
          _ = -(-vy + 1) + 1 := by rw [h]
          _ = vy := by ring
      · intro h; calc -ey = -(ey + 1) + 1 := by ring
          _ = -vy + 1 := by rw [h]
    simp only [h1, h2]

private lemma toric2D_rank_hX (q : ℕ) [NeZero q] :
    (toricCode2D q).hX.rank = q ^ 2 - 1 := by
  let sumFn : (ZMod q × ZMod q → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w ↦ ∑ p : ZMod q × ZMod q, w p
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun c w ↦ by simp [Finset.mul_sum] }
  have hrange : LinearMap.range (toricCode2D q).hX.mulVecLin = LinearMap.ker sumFn := by
    ext w
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, LinearMap.mem_ker, sumFn,
      LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨v, rfl⟩
      simp only [Fintype.sum_prod_type, toric2D_hX_mulVec_apply, Finset.sum_add_distrib]
      have hL1 : (∑ x : ZMod q, ∑ y : ZMod q, (v (.inl (x, y)) + v (.inl (x - 1, y)))) = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun y _ ↦ sum_zmod_add_sub_one (fun x ↦ v (.inl (x, y)))
      have hL2 : (∑ x : ZMod q, ∑ y : ZMod q, (v (.inr (x, y)) + v (.inr (x, y - 1)))) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ sum_zmod_add_sub_one (fun y ↦ v (.inr (x, y)))
      calc
        (∑ x, ∑ y, v (.inl (x, y))) + (∑ x, ∑ y, v (.inl (x - 1, y))) +
            (∑ x, ∑ y, v (.inr (x, y))) + (∑ x, ∑ y, v (.inr (x, y - 1)))
          = (∑ x, ∑ y, (v (.inl (x, y)) + v (.inl (x - 1, y)))) +
              (∑ x, ∑ y, (v (.inr (x, y)) + v (.inr (x, y - 1)))) := by
            simp only [Finset.sum_add_distrib, add_assoc]
        _ = 0 := by rw [hL1, hL2, add_zero]
    · intro hw
      rw [Fintype.sum_prod_type, Finset.sum_comm] at hw
      obtain ⟨fy, hfy⟩ := exists_prefix_add_prev_eq hw
      have hrow : ∀ y : ZMod q,
          ∑ x : ZMod q, (w (x, y) + if x = 0 then ∑ x' : ZMod q, w (x', y) else 0) = 0 := by
        intro y
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : ZMod q)]
        simp only [Finset.mem_univ, ↓reduceIte]
        exact zmod2_add_self _
      choose fx hfx using fun y ↦ exists_prefix_add_prev_eq (hrow y)
      refine ⟨fun
        | .inl (x, y) => fx y x
        | .inr (x, y) => if x = 0 then fy y else 0, ?_⟩
      ext ⟨vx, vy⟩
      rw [toric2D_hX_mulVec_apply]
      dsimp only
      by_cases hvx : vx = 0
      · subst hvx
        simp only [↓reduceIte, hfx vy 0]
        rw [add_assoc (w (0, vy) + ∑ x', w (x', vy)), hfy vy,
          add_assoc (w (0, vy)), zmod2_add_self, add_zero]
      · simp only [hvx, ↓reduceIte, add_zero, hfx vy vx]
  have hsurj : Function.Surjective sumFn := by
    intro c
    refine ⟨Pi.single (0, 0) c, ?_⟩
    simp [sumFn]
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker sumFn) = q ^ 2 - 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker sumFn
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, Fintype.card_prod, ZMod.card] at hrk
    have hqpos : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (NeZero.pos q)
    rw [sq] at hqpos ⊢
    omega
  rw [Matrix.rank, hrange, hker_dim]

private lemma toric2D_rank_hZ (q : ℕ) [NeZero q] :
    (toricCode2D q).hZ.rank = q ^ 2 - 1 := by
  have h := congrArg Matrix.rank (toric2D_hZ_submatrix_eq_hX q)
  rw [Matrix.rank_submatrix] at h
  rw [h, toric2D_rank_hX]

/-- For `2 ≤ q`, `toricCode2D q` encodes `logicalDim = 2` logical qubits. -/
theorem logicalDim_toricCode2D (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    (toricCode2D q).logicalDim = 2 := by
  rw [logicalDim_def, card_toricCode2D_qubits, toric2D_rank_hX, toric2D_rank_hZ]
  have hq2 : 4 ≤ q ^ 2 := by nlinarith
  omega

/-- Extended `Z`-distance of `toricCode2D q` (`2 ≤ q`) is `q`. -/
theorem zDistENat_toricCode2D (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    (toricCode2D q).zDistENat = q := by
  let Φ : (toricCode2D q).zNormalizerCode →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    { toFun := fun v ↦ ![∑ y : ZMod q, v.1 (.inl (0, y)), ∑ x : ZMod q, v.1 (.inr (x, 0))]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp [Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext i; fin_cases i <;> simp [Finset.mul_sum] }
  have hsub_ker : (toricCode2D q).zStabilizerCode.comap (toricCode2D q).zNormalizerCode.subtype ≤
      LinearMap.ker Φ := by
    rintro ⟨v, _⟩ hv
    rw [Submodule.mem_comap, Submodule.coe_subtype, mem_zStabilizerCode_iff] at hv
    obtain ⟨a, rfl⟩ := hv
    rw [LinearMap.mem_ker]
    ext i
    fin_cases i
    · simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, toric2D_vecMul_hZ_inl]
      exact sum_zmod_add_sub_one (fun y ↦ a (0, y))
    · simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, toric2D_vecMul_hZ_inr]
      exact sum_zmod_add_sub_one (fun x ↦ a (x, 0))
  let vHoriz : (ZMod q × ZMod q) ⊕ (ZMod q × ZMod q) → ZMod 2 := fun
    | .inl (_, y) => if y = 0 then 1 else 0
    | .inr _ => 0
  let vVert : (ZMod q × ZMod q) ⊕ (ZMod q × ZMod q) → ZMod 2 := fun
    | .inl _ => 0
    | .inr (x, _) => if x = 0 then 1 else 0
  have hvHoriz_norm : vHoriz ∈ (toricCode2D q).zNormalizerCode := by
    rw [mem_zNormalizerCode_iff]
    ext ⟨vx, vy⟩
    rw [toric2D_hX_mulVec_apply]
    simp only [vHoriz, Pi.zero_apply]
    by_cases hvy : vy = 0 <;> simp [hvy, zmod2_add_self]
  have hvVert_norm : vVert ∈ (toricCode2D q).zNormalizerCode := by
    rw [mem_zNormalizerCode_iff]
    ext ⟨vx, vy⟩
    rw [toric2D_hX_mulVec_apply]
    simp only [vVert, Pi.zero_apply]
    by_cases hvx : vx = 0 <;> simp [hvx, zmod2_add_self]
  have hΦ_horiz : Φ ⟨vHoriz, hvHoriz_norm⟩ = ![1, 0] := by
    ext i
    fin_cases i
    · simp [Φ, vHoriz]
    · simp [Φ, vHoriz]
  have hΦ_vert : Φ ⟨vVert, hvVert_norm⟩ = ![0, 1] := by
    ext i
    fin_cases i
    · simp [Φ, vVert]
    · simp [Φ, vVert]
  have hsurj : Function.Surjective Φ := by
    intro y
    refine ⟨y 0 • ⟨vHoriz, hvHoriz_norm⟩ + y 1 • ⟨vVert, hvVert_norm⟩, ?_⟩
    rw [map_add, map_smul, map_smul, hΦ_horiz, hΦ_vert]
    ext i
    fin_cases i <;> simp
  have hdim_norm : Module.finrank (ZMod 2) (toricCode2D q).zNormalizerCode = q ^ 2 + 1 := by
    rw [zNormalizerCode_def, Matrix.finrank_checkedBy, card_toricCode2D_qubits, toric2D_rank_hX]
    have hq2 : 4 ≤ q ^ 2 := by nlinarith
    omega
  have hdim_stab : Module.finrank (ZMod 2) (toricCode2D q).zStabilizerCode = q ^ 2 - 1 := by
    rw [zStabilizerCode_def, Matrix.finrank_generatedBy, toric2D_rank_hZ]
  have hker_eq : LinearMap.ker Φ =
      (toricCode2D q).zStabilizerCode.comap (toricCode2D q).zNormalizerCode.subtype := by
    refine finrank_ker_eq_of_surj_quot (commutes_toricCode2D q).zStabilizerCode_le_zNormalizerCode
      Φ hsub_ker hsurj ?_
    have hq2 : 4 ≤ q ^ 2 := by nlinarith
    omega
  have hvHoriz_wt : hammingNorm vHoriz = q := by
    rw [← card_support_eq_hammingNorm]
    have hsupp : support vHoriz =
        (Finset.univ : Finset (ZMod q)).image (fun x ↦ Sum.inl (x, (0 : ZMod q))) := by
      ext (⟨x, y⟩ | ⟨x, y⟩) <;> simp [vHoriz, eq_comm]
    rw [hsupp, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).1),
      Finset.card_univ, ZMod.card]
  have hvHoriz_not_stab : vHoriz ∉ (toricCode2D q).zStabilizerCode := by
    intro hmem
    have hker : ⟨vHoriz, hvHoriz_norm⟩ ∈ LinearMap.ker Φ := by
      rw [hker_eq]
      exact hmem
    rw [LinearMap.mem_ker, hΦ_horiz] at hker
    have h0 := congrFun hker 0
    simp at h0
  refine le_antisymm ?_ ?_
  · exact (zDistENat_le_hammingNorm hvHoriz_norm hvHoriz_not_stab).trans_eq (by rw [hvHoriz_wt])
  · rw [le_zDistENat_iff]
    intro v hv_norm hv_not_stab
    have hv_hx : (toricCode2D q).hX *ᵥ v = 0 := (mem_zNormalizerCode_iff _ _).mp hv_norm
    have hΦ_ne : Φ ⟨v, hv_norm⟩ ≠ 0 := by
      intro h0
      have hmem : ⟨v, hv_norm⟩ ∈ LinearMap.ker Φ := h0
      rw [hker_eq] at hmem
      exact hv_not_stab hmem
    have hor : Φ ⟨v, hv_norm⟩ 0 ≠ 0 ∨ Φ ⟨v, hv_norm⟩ 1 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hΦ_ne
      ext i
      fin_cases i <;> simp [hall.1, hall.2]
    rcases hor with h0 | h1
    · have hslice : ∀ x : ZMod q, (∑ y : ZMod q, v (.inl (x, y))) ≠ 0 := by
        have hconst : ∀ x : ZMod q,
            (∑ y : ZMod q, v (.inl (x, y))) = ∑ y : ZMod q, v (.inl (0, y)) := by
          refine eq_zero_of_add_sub_one_eq_zero _ fun x ↦ ?_
          have hsum0 : ∑ y : ZMod q, ((toricCode2D q).hX *ᵥ v) (x, y) = 0 := by
            simp [hv_hx]
          simp only [toric2D_hX_mulVec_apply, Finset.sum_add_distrib, add_assoc] at hsum0
          have hvert : (∑ y : ZMod q, v (.inr (x, y))) +
              (∑ y : ZMod q, v (.inr (x, y - 1))) = 0 := by
            rw [← Finset.sum_add_distrib]
            exact sum_zmod_add_sub_one (fun y ↦ v (.inr (x, y)))
          rw [hvert, add_zero] at hsum0
          exact hsum0
        intro x
        rw [hconst x]
        exact h0
      have hle := card_slices_le_hammingNorm v
        ⟨fun p : ZMod q × ZMod q ↦ Sum.inl p, fun _ _ h ↦ Sum.inl.inj h⟩ hslice
      rw [ZMod.card] at hle
      exact Nat.cast_le.mpr hle
    · have hslice : ∀ y : ZMod q, (∑ x : ZMod q, v (.inr (x, y))) ≠ 0 := by
        have hconst : ∀ y : ZMod q,
            (∑ x : ZMod q, v (.inr (x, y))) = ∑ x : ZMod q, v (.inr (x, 0)) := by
          refine eq_zero_of_add_sub_one_eq_zero _ fun y ↦ ?_
          have hsum0 : ∑ x : ZMod q, ((toricCode2D q).hX *ᵥ v) (x, y) = 0 := by
            simp [hv_hx]
          simp only [toric2D_hX_mulVec_apply, Finset.sum_add_distrib, add_assoc] at hsum0
          have hhoriz : (∑ x : ZMod q, v (.inl (x, y))) +
              (∑ x : ZMod q, v (.inl (x - 1, y))) = 0 := by
            rw [← Finset.sum_add_distrib]
            exact sum_zmod_add_sub_one (fun x ↦ v (.inl (x, y)))
          rw [← add_assoc, hhoriz, zero_add] at hsum0
          exact hsum0
        intro y
        rw [hconst y]
        exact h1
      have hle := card_slices_le_hammingNorm v
        ⟨fun p : ZMod q × ZMod q ↦ Sum.inr (p.2, p.1), fun a b h ↦ by
          have hp := Prod.mk.inj (Sum.inr.inj h)
          exact Prod.ext hp.2 hp.1⟩ hslice
      rw [ZMod.card] at hle
      exact Nat.cast_le.mpr hle

/-- Extended `X`-distance of `toricCode2D q` (`2 ≤ q`) is `q`. -/
theorem xDistENat_toricCode2D (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    (toricCode2D q).xDistENat = q := by
  have hx_eq_z : (toricCode2D q).xDistENat = (toricCode2D q).zDistENat := by
    let eQ := toric2DDualQubit q
    let eC := toric2DDualCheck q
    have hmap_norm : ∀ v, v ∈ (toricCode2D q).xNormalizerCode ↔
        (v ∘ eQ) ∈ (toricCode2D q).zNormalizerCode := by
      intro v
      simp only [mem_xNormalizerCode_iff, mem_zNormalizerCode_iff, funext_iff, Prod.forall,
        Matrix.mulVec_apply, dotProduct, Function.comp_apply, Pi.zero_apply]
      constructor
      · intro hv vx vy
        have h := hv (-vx) (-vy)
        rw [← Equiv.sum_comp eQ] at h
        refine (Finset.sum_congr rfl fun q_idx _ ↦ ?_).trans h
        congr 1
        have hsub := congrFun (congrFun (toric2D_hZ_submatrix_eq_hX q) (vx, vy)) q_idx
        simpa [Matrix.submatrix_apply, eC, toric2DDualCheck] using hsub.symm
      · intro hv fx fy
        have h := hv (-fx) (-fy)
        rw [← Equiv.sum_comp eQ]
        refine (Finset.sum_congr rfl fun q_idx _ ↦ ?_).trans h
        congr 1
        have hsub := congrFun (congrFun (toric2D_hZ_submatrix_eq_hX q) (-fx, -fy)) q_idx
        simpa [Matrix.submatrix_apply, eC, toric2DDualCheck] using hsub
    have hmap_stab : ∀ v, v ∈ (toricCode2D q).xStabilizerCode ↔
        (v ∘ eQ) ∈ (toricCode2D q).zStabilizerCode := by
      intro v
      simp only [mem_xStabilizerCode_iff, mem_zStabilizerCode_iff, funext_iff, Matrix.vecMul,
        dotProduct, Function.comp_apply]
      have heQ_invol : ∀ q_idx, eQ (eQ q_idx) = q_idx := by
        rintro (⟨x, y⟩ | ⟨x, y⟩) <;> simp [eQ, toric2DDualQubit]
      have heQ_symm : ∀ q_idx, eQ.symm q_idx = eQ q_idx := by
        rintro (⟨x, y⟩ | ⟨x, y⟩) <;> rfl
      have heC_invol : ∀ c_idx, eC (eC c_idx) = c_idx := by
        intro c_idx; ext <;> simp [eC, toric2DDualCheck]
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨a ∘ eC.symm, fun q_idx ↦ ?_⟩
        rw [← Equiv.sum_comp eC]
        refine (Finset.sum_congr rfl fun c_idx _ ↦ ?_).trans (ha (eQ q_idx))
        refine congrArg₂ (· * ·) (by simp) ?_
        have hsub := congrFun (congrFun (toric2D_hZ_submatrix_eq_hX q) c_idx) (eQ q_idx)
        simp only [Matrix.submatrix_apply] at hsub
        change (toricCode2D q).hZ (eC c_idx) (eQ (eQ q_idx)) =
          (toricCode2D q).hX c_idx (eQ q_idx) at hsub
        rwa [heQ_invol] at hsub
      · rintro ⟨a, ha⟩
        refine ⟨a ∘ eC, fun q_idx ↦ ?_⟩
        rw [← Equiv.sum_comp eC]
        refine (Finset.sum_congr rfl fun c_idx _ ↦ ?_).trans
          ((ha (eQ.symm q_idx)).trans (by simp))
        refine congrArg₂ (· * ·) (by simp [heC_invol]) ?_
        have hsub := congrFun (congrFun (toric2D_hZ_submatrix_eq_hX q) (eC c_idx)) q_idx
        simp only [Matrix.submatrix_apply] at hsub
        change (toricCode2D q).hZ (eC (eC c_idx)) (eQ q_idx) =
          (toricCode2D q).hX (eC c_idx) q_idx at hsub
        rw [heC_invol, ← heQ_symm] at hsub
        exact hsub.symm
    have hmap_wt : ∀ v : (ZMod q × ZMod q) ⊕ (ZMod q × ZMod q) → ZMod 2,
        hammingNorm (v ∘ eQ) = hammingNorm v := by
      intro v
      rw [← card_support_eq_hammingNorm, ← card_support_eq_hammingNorm]
      refine Finset.card_bij (fun i _ ↦ eQ i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ eQ.injective h)
        (fun j hj ↦ ⟨eQ.symm j, ?_, eQ.apply_symm_apply j⟩)
      · simp only [mem_support_iff, Function.comp_apply] at hi ⊢; exact hi
      · simp only [mem_support_iff, Function.comp_apply] at hj ⊢; simpa using hj
    rw [xDistENat_def, zDistENat_def]
    congr 1
    ext d
    simp only [Set.mem_image, Set.mem_sdiff, SetLike.mem_coe]
    constructor
    · rintro ⟨v, ⟨hn, hs⟩, rfl⟩
      exact ⟨v ∘ eQ, ⟨(hmap_norm v).mp hn, fun h ↦ hs ((hmap_stab v).mpr h)⟩,
        congrArg Nat.cast (hmap_wt v)⟩
    · rintro ⟨w, ⟨hn, hs⟩, rfl⟩
      refine ⟨w ∘ eQ.symm, ⟨(hmap_norm _).mpr ?_, fun h ↦ hs ?_⟩, ?_⟩
      · have hcomp : (w ∘ eQ.symm) ∘ eQ = w := by ext x; simp
        rwa [hcomp]
      · have hcomp : (w ∘ eQ.symm) ∘ eQ = w := by ext x; simp
        rw [← hcomp]
        exact (hmap_stab _).mp h
      · have hcomp : (w ∘ eQ.symm) ∘ eQ = w := by ext x; simp
        conv_rhs => rw [← hcomp]
        exact congrArg Nat.cast (hmap_wt (w ∘ eQ.symm)).symm
  rw [hx_eq_z, zDistENat_toricCode2D q hq]

/-- For `2 ≤ q`, the CSS distance of `toricCode2D q` equals `q`. -/
theorem dist_toricCode2D (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    (toricCode2D q).dist = q := by
  have hz : (toricCode2D q).zDist = q := by
    have h := zDistENat_eq_coe_zDist (C := toricCode2D q)
      (by rw [zDistENat_toricCode2D q hq]; simp)
    rw [zDistENat_toricCode2D q hq] at h
    exact (Nat.cast_inj.mp h).symm
  have hx : (toricCode2D q).xDist = q := by
    have h := xDistENat_eq_coe_xDist (C := toricCode2D q)
      (by rw [xDistENat_toricCode2D q hq]; simp)
    rw [xDistENat_toricCode2D q hq] at h
    exact (Nat.cast_inj.mp h).symm
  rw [dist_def, hx, hz, min_self]

end ToricCode2D

end CSSCode

end QuantumCoding
