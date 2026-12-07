/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Circuit.MultiOutput
public import Mathlib.Data.Fin.Tuple.Basic

import PaperLib.Computability.Circuit.Defs.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Hom.Lattice

/-!
# Boolean Algebra Homomorphism Semantics for Iterated Wire Substitution

This module proves that bounded-lattice homomorphisms between Boolean algebras commute with
two-stage wire substitution, two-stage gate substitution, multi-output circuit evaluation, and
sequential multi-output circuit composition, together with associativity and three-stage size
additivity of `BooleanCircuit.MultiCircuit.comp` under standard Lean axioms.

## Main declarations

* `wireSubst_comp_evalVal_hom_gen`, `wireSubst_comp_evalVal_hom`,
  `gateSubst_comp_evalVal_hom`, `multiCircuit_eval_hom`, `multiCircuit_comp_eval_hom`,
  `multiCircuit_comp_assoc_eval`, and `multiCircuit_comp_size_add`.
-/

public section

namespace PaperLib.Computability.Circuit

open BooleanCircuit

private lemma wireSubst_evalVal_hom_aux {α β B₁ B₂ F : Type*}
    [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    [FunLike F B₁ B₂] [BoundedLatticeHomClass F B₁ B₂]
    {s₁ k : ℕ} (φ : F) (σ : β → Wire α s₁)
    (v : α → B₁) (g₁ : Fin s₁ → B₁) (g₂ : Fin k → B₁) (g₁₂ : Fin (s₁ + k) → B₂)
    (hg₁ : ∀ i : Fin s₁, g₁₂ (i.castLE (Nat.le_add_right s₁ k)) = φ (g₁ i))
    (hg₂ : ∀ j : Fin k, g₁₂ ⟨s₁ + j.val, Nat.add_lt_add_left j.isLt s₁⟩ = φ (g₂ j))
    (w : Wire β k) :
    (w.subst σ).evalVal (φ ∘ v) g₁₂ =
      φ (w.evalVal (fun b ↦ (σ b).evalVal v g₁) g₂) := by
  rw [Wire.evalVal_subst σ (φ ∘ v) (φ ∘ g₁) (φ ∘ g₂) g₁₂ hg₁ hg₂ w]
  have hσ : (fun b ↦ (σ b).evalVal (φ ∘ v) (φ ∘ g₁)) =
      φ ∘ (fun b ↦ (σ b).evalVal v g₁) := by
    funext b
    exact (Wire.map_evalVal φ (map_bot φ) (map_top φ) v g₁ (σ b)).symm
  rw [hσ]
  exact (Wire.map_evalVal φ (map_bot φ) (map_top φ)
    (fun b ↦ (σ b).evalVal v g₁) g₂ w).symm

/-- Two-stage wire substitution commutes with any bounded-lattice homomorphism `φ : B₁ → B₂`
between Boolean algebras, for any combined gate-value vector `g₁₂₃` agreeing with `φ ∘ g₁`,
`φ ∘ g₂`, and `φ ∘ g₃` on the three consecutive segments. -/
theorem wireSubst_comp_evalVal_hom_gen {α β γ B₁ B₂ F : Type*}
    [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    [FunLike F B₁ B₂] [BoundedLatticeHomClass F B₁ B₂]
    {s₁ s₂ k : ℕ} (φ : F) (σ₁ : β → Wire α s₁) (σ₂ : γ → Wire β s₂)
    (v : α → B₁) (g₁ : Fin s₁ → B₁) (g₂ : Fin s₂ → B₁) (g₃ : Fin k → B₁)
    (g₁₂₃ : Fin (s₁ + (s₂ + k)) → B₂)
    (hg₁ : ∀ i : Fin s₁, g₁₂₃ (i.castLE (Nat.le_add_right s₁ (s₂ + k))) = φ (g₁ i))
    (hg₂ : ∀ j : Fin s₂, g₁₂₃ ⟨s₁ + j.val, by omega⟩ = φ (g₂ j))
    (hg₃ : ∀ l : Fin k, g₁₂₃ ⟨s₁ + (s₂ + l.val), by omega⟩ = φ (g₃ l))
    (w : Wire γ k) :
    ((w.subst σ₂).subst σ₁).evalVal (φ ∘ v) g₁₂₃ =
      φ (w.evalVal (fun c ↦ (σ₂ c).evalVal (fun b ↦ (σ₁ b).evalVal v g₁) g₂) g₃) := by
  let g₂₃ : Fin (s₂ + k) → B₁ := Fin.append g₂ g₃
  have hg₂₃ : ∀ r : Fin (s₂ + k),
      g₁₂₃ ⟨s₁ + r.val, Nat.add_lt_add_left r.isLt s₁⟩ = φ (g₂₃ r) := by
    intro r
    by_cases hr : r.val < s₂
    · have hg₂r := hg₂ ⟨r.val, hr⟩
      have hcast : r = Fin.castAdd k ⟨r.val, hr⟩ := Fin.ext rfl
      have hval : g₂₃ r = g₂ ⟨r.val, hr⟩ := by
        conv_lhs => rw [hcast]
        exact Fin.append_left g₂ g₃ ⟨r.val, hr⟩
      rw [hval]
      exact hg₂r
    · have hg₃r := hg₃ ⟨r.val - s₂, by omega⟩
      have hcast : r = Fin.natAdd s₂ ⟨r.val - s₂, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_natAdd]; omega)
      have hval : g₂₃ r = g₃ ⟨r.val - s₂, by omega⟩ := by
        conv_lhs => rw [hcast]
        exact Fin.append_right g₂ g₃ ⟨r.val - s₂, by omega⟩
      have hadd : (⟨s₁ + r.val, Nat.add_lt_add_left r.isLt s₁⟩ : Fin (s₁ + (s₂ + k))) =
          ⟨s₁ + (s₂ + (r.val - s₂)), by omega⟩ := Fin.ext (by simp; omega)
      rw [hval, hadd]
      exact hg₃r
  rw [wireSubst_evalVal_hom_aux φ σ₁ v g₁ g₂₃ g₁₂₃ hg₁ hg₂₃ (w.subst σ₂)]
  congr 1
  apply Wire.evalVal_subst σ₂ (fun b ↦ (σ₁ b).evalVal v g₁) g₂ g₃ g₂₃
  · intro i
    have hi : i.castLE (Nat.le_add_right s₂ k) = Fin.castAdd k i := Fin.ext rfl
    rw [hi]
    exact Fin.append_left g₂ g₃ i
  · intro j
    have hj : (⟨s₂ + j.val, Nat.add_lt_add_left j.isLt s₂⟩ : Fin (s₂ + k)) =
        Fin.natAdd s₂ j := Fin.ext rfl
    rw [hj]
    exact Fin.append_right g₂ g₃ j

/-- Two-stage wire substitution commutes with bounded-lattice homomorphisms using nested
`Fin.append` for the gate-value vectors. -/
@[simp]
theorem wireSubst_comp_evalVal_hom {α β γ B₁ B₂ F : Type*}
    [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    [FunLike F B₁ B₂] [BoundedLatticeHomClass F B₁ B₂]
    {s₁ s₂ k : ℕ} (φ : F) (σ₁ : β → Wire α s₁) (σ₂ : γ → Wire β s₂)
    (v : α → B₁) (g₁ : Fin s₁ → B₁) (g₂ : Fin s₂ → B₁) (g₃ : Fin k → B₁)
    (w : Wire γ k) :
    ((w.subst σ₂).subst σ₁).evalVal (φ ∘ v)
        (Fin.append (φ ∘ g₁) (Fin.append (φ ∘ g₂) (φ ∘ g₃))) =
      φ (w.evalVal (fun c ↦ (σ₂ c).evalVal (fun b ↦ (σ₁ b).evalVal v g₁) g₂) g₃) := by
  apply wireSubst_comp_evalVal_hom_gen φ σ₁ σ₂ v g₁ g₂ g₃
  · intro i
    have hi : i.castLE (Nat.le_add_right s₁ (s₂ + k)) = Fin.castAdd (s₂ + k) i := Fin.ext rfl
    rw [hi, Fin.append_left]; rfl
  · intro j
    have hj : (⟨s₁ + j.val, by omega⟩ : Fin (s₁ + (s₂ + k))) =
        Fin.natAdd s₁ (Fin.castAdd k j) := Fin.ext rfl
    rw [hj, Fin.append_right, Fin.append_left]; rfl
  · intro l
    have hl : (⟨s₁ + (s₂ + l.val), by omega⟩ : Fin (s₁ + (s₂ + k))) =
        Fin.natAdd s₁ (Fin.natAdd s₂ l) := Fin.ext rfl
    rw [hl, Fin.append_right, Fin.append_right]; rfl

/-- Two-stage gate substitution commutes with any bounded-lattice homomorphism `φ : B₁ → B₂`
between Boolean algebras. -/
@[simp]
theorem gateSubst_comp_evalVal_hom {α β γ B₁ B₂ F : Type*}
    [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    [FunLike F B₁ B₂] [BoundedLatticeHomClass F B₁ B₂]
    {s₁ s₂ k : ℕ} (φ : F) (σ₁ : β → Wire α s₁) (σ₂ : γ → Wire β s₂)
    (v : α → B₁) (g₁ : Fin s₁ → B₁) (g₂ : Fin s₂ → B₁) (g₃ : Fin k → B₁)
    (g : Gate γ k) :
    ((g.subst σ₂).subst σ₁).evalVal (φ ∘ v)
        (Fin.append (φ ∘ g₁) (Fin.append (φ ∘ g₂) (φ ∘ g₃))) =
      φ (g.evalVal (fun c ↦ (σ₂ c).evalVal (fun b ↦ (σ₁ b).evalVal v g₁) g₂) g₃) := by
  cases g with
  | compl w =>
    simp only [Gate.subst_compl, Gate.evalVal_compl, wireSubst_comp_evalVal_hom, map_compl']
  | inf w₁ w₂ =>
    simp only [Gate.subst_inf, Gate.evalVal_inf, wireSubst_comp_evalVal_hom, map_inf]
  | sup w₁ w₂ =>
    simp only [Gate.subst_sup, Gate.evalVal_sup, wireSubst_comp_evalVal_hom, map_sup]

/-- Bounded-lattice homomorphisms commute with evaluation of a multi-output Boolean circuit. -/
theorem multiCircuit_eval_hom {α β B₁ B₂ F : Type*}
    [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    [FunLike F B₁ B₂] [BoundedLatticeHomClass F B₁ B₂]
    (φ : F) (C : MultiCircuit α β) (v : α → B₁) (y : β) :
    C.eval (φ ∘ v) y = φ (C.eval v y) := by
  rw [← C.eval_toCircuit y (φ ∘ v), ← C.eval_toCircuit y v]
  exact (Circuit.boundedLatticeHom_eval (C.toCircuit y) φ v).symm

/-- Bounded-lattice homomorphisms commute with sequential composition of multi-output circuits. -/
theorem multiCircuit_comp_eval_hom {α β γ B₁ B₂ F : Type*}
    [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    [FunLike F B₁ B₂] [BoundedLatticeHomClass F B₁ B₂]
    (φ : F) (C₁ : MultiCircuit α β) (C₂ : MultiCircuit β γ) (v : α → B₁) (y : γ) :
    (C₁.comp C₂).eval (φ ∘ v) y = φ (C₂.eval (C₁.eval v) y) := by
  rw [multiCircuit_eval_hom φ (C₁.comp C₂) v y, MultiCircuit.eval_comp]

/-- Evaluation of multi-output circuit composition is associative. -/
theorem multiCircuit_comp_assoc_eval {α β γ δ B : Type*} [BooleanAlgebra B]
    (C₁ : MultiCircuit α β) (C₂ : MultiCircuit β γ) (C₃ : MultiCircuit γ δ) (v : α → B) :
    ((C₁.comp C₂).comp C₃).eval v = (C₁.comp (C₂.comp C₃)).eval v := by
  simp only [MultiCircuit.eval_comp]

/-- Multi-output circuit composition has exact additive size across three-stage composition. -/
theorem multiCircuit_comp_size_add {α β γ δ : Type*}
    (C₁ : MultiCircuit α β) (C₂ : MultiCircuit β γ) (C₃ : MultiCircuit γ δ) :
    ((C₁.comp C₂).comp C₃).size = C₁.size + C₂.size + C₃.size ∧
      (C₁.comp (C₂.comp C₃)).size = C₁.size + C₂.size + C₃.size :=
  ⟨by simp only [MultiCircuit.size_comp], by simp only [MultiCircuit.size_comp, Nat.add_assoc]⟩

end PaperLib.Computability.Circuit

end
